################################################################################
# MSc2026 Empirical Methods Seminar – Seminar paper
#
# This script runs the full empirical analysis for the Enterprise Book-to-Market
# (EBM) signal. It does the following:
#
# Part 1:
#   - Replicates the EBM long-short return under four portfolio constructions:
#       1) ALL stocks, equal-weighted
#       2) ALL stocks, value-weighted
#       3) NYSE breakpoints, equal-weighted
#       4) NYSE breakpoints, value-weighted
#   - Compares the replication results to the benchmark from Table 2
#
# Part 2:
#   - Evaluates the factor descriptively
#   - Calculates average returns by decile
#   - Calculates long-short summary statistics
#   - Produces plots for cumulative wealth, drawdown, and decile means
#
# Part 3A:
#   - Tests whether EBM earns alpha relative to CAPM, FF3, and FF-C4
#   - Uses Newey-West standard errors with lag length 3
#
# Part 3B:
#   - Tests whether adding EBM improves the pricing of industry portfolios
#   - Uses the GRS test to compare FF-C4 versus FF-C4 + EBM
#   - Also computes alpha diagnostics across industry portfolios
#
# Part 4:
#   - Examines whether EBM overlaps with existing benchmark factors
#   - Computes correlations
#   - Runs a spanning regression
#   - Runs reverse regressions
#
################################################################################

# ----------------------------
# 0) SETTINGS 
# ----------------------------

# Path to the SQLite database used for the empirical analysis
DB_PATH <- "/home/shared/data/tidy_finance.sqlite"

# Folder where all output files (tables, figures, RDS files) will be saved
OUT_DIR <- "outputs"

# BENCHMARK COMPARISON From Table 2

BENCH_MEAN_RET_PCT <- 0.31
BENCH_T_STAT       <- 4.14

# SIGNAL CONSTRUCTION AND SAMPLE CHOICES
# SIGN_DIR = +1 means "high EBM stocks are bought, low EBM stocks are sold"
SIGN_DIR <- 1

# Number of sorting groups; 10 means deciles
N_BINS <- 10

# Month in which the signal is formed; 6 = June
START_MONTH <- 6

# Minimum absolute stock price required to remain in the sample
PRICE_MIN <- 5

# Sample period in yyyymm format
SAMPLE_START <- 196301
SAMPLE_END   <- 200112

# Newey-West lag length used in time-series regressions
NW_LAG <- 3

# BASELINE VERSION FOR PARTS 2-4
#
# "ALL_EW", "ALL_VW", "NYSE_EW", "NYSE_VW"
MAIN_VERSION <- "NYSE_VW"

# INDUSTRY PORTFOLIO RETURN SETTING
# 
# If FALSE, the script subtracts the risk-free rate because the industry
# portfolio returns are assumed to be raw returns, not excess returns.
PORT_RET_ARE_EXCESS <- FALSE

# AUTOMATIC UNIT SCALING
# 
# If TRUE, the script tries to detect whether returns/factors are stored
# in percentage form (e.g. 0.5 = 0.5%) and, if so, divides them by 100.
AUTO_SCALE <- TRUE

# DATE-MAPPING TEST WINDOW
# 
# This is used only when testing how the date field in crsp_monthly
# should be mapped into yyyymm format for the price screen.
TEST_START <- 199001
TEST_END   <- 199512
TEST_LIMIT <- 200000


#######################################
# 1) PACKAGES (auto-install if missing)
#######################################

# List of required R packages
req_pkgs <- c(
  "DBI","RSQLite","dplyr","dbplyr",
  "lmtest","sandwich","broom","GRS.test",
  "ggplot2","knitr","kableExtra"
)

# Checks which packages are missing
to_install <- req_pkgs[!vapply(req_pkgs, requireNamespace, logical(1), quietly = TRUE)]

# Install missing packages automatically
if (length(to_install) > 0) {
  install.packages(to_install, repos = "https://cloud.r-project.org")
}

# Load packages quietly so that the console stays readable
suppressPackageStartupMessages({
  library(DBI)         # database connection tools
  library(RSQLite)     # SQLite support
  library(dplyr)       # data manipulation
  library(dbplyr)      # database manipulation with dplyr syntax
  library(lmtest)      # regression testing
  library(sandwich)    # robust / Newey-West covariance estimators
  library(broom)       # tidy model outputs
  library(GRS.test)    # Gibbons-Ross-Shanken test
  library(ggplot2)     # plotting
  library(knitr)       # formatted tables
  library(kableExtra)  # nicer table formatting
})

# Create the output directory if it does not already exist
if (!dir.exists(OUT_DIR)) dir.create(OUT_DIR, recursive = TRUE)

###############################################
# 2) HELPERS (small utilities used throughout)
###############################################

# Function: pick_col()
# 
# This function tries to find a column name in a dataset using several
# possible patterns. This is useful because variable names sometimes differ
# across tables, for example "mktrf" versus "mkt_rf".
pick_col <- function(nms, patterns, label) {
  hits <- grep(paste(patterns, collapse = "|"), nms, ignore.case = TRUE, value = TRUE)
  if (length(hits) == 0) {
    stop(sprintf(
      "Could not find %s column. Available: %s",
      label, paste(nms, collapse = ", ")
    ))
  }
  hits[1]
}

# Function: auto_scale_vec()
# 
# This function checks whether a numeric vector is likely stored in percent
# rather than in decimal form. If the median absolute value is larger than 1,
# the function assumes percent units and divides by 100.
auto_scale_vec <- function(x) {
  if (!AUTO_SCALE) return(x)
  med <- median(abs(x), na.rm = TRUE)
  if (is.finite(med) && med > 1) x / 100 else x
}

# Function: auto_scale_df_numeric()
# 
# Apply the same scaling rule to all numeric columns in a data frame, except
# for columns listed in "exclude".
auto_scale_df_numeric <- function(df, exclude = character()) {
  for (nm in names(df)) {
    if (nm %in% exclude) next
    if (is.numeric(df[[nm]])) df[[nm]] <- auto_scale_vec(df[[nm]])
  }
  df
}

# Function: make_yyyymm()
# 
# If the dataset does not already contain a "yyyymm" column, create it from
# a date-like column.
make_yyyymm <- function(df) {
  if ("yyyymm" %in% names(df)) return(df)
  date_col <- pick_col(names(df), c("^month$","^date$","ym$"), "date/month")
  df$yyyymm <- as.integer(format(as.Date(df[[date_col]]), "%Y%m"))
  df
}

# Function: nw_alpha_table()
# 
# Runs a time-series regression and returns a compact table with:
# - model name
# - alpha (intercept)
# - Newey-West t-statistic for alpha
# - number of observations
# - R-squared
nw_alpha_table <- function(dep, rhs, data, lag = 3, model_name = rhs) {
  fml <- as.formula(paste(dep, "~", rhs))
  fit <- lm(fml, data = data)
  ct  <- lmtest::coeftest(
    fit,
    vcov. = sandwich::NeweyWest(fit, lag = lag, prewhite = FALSE)
  )
  data.frame(
    model = model_name,
    alpha = unname(ct[1, "Estimate"]),
    t_alpha_nw = unname(ct[1, "t value"]),
    n = nobs(fit),
    r2 = summary(fit)$r.squared
  )
}

# Functions: GRS output extraction
# 
# The exact structure of the GRS.test output may differ slightly across
# package versions. These helper functions try several possible names and
# extract the first valid numeric result.
get_first_numeric <- function(x, candidates) {
  for (nm in candidates) {
    if (!is.null(x[[nm]]) && length(x[[nm]]) >= 1 &&
        is.finite(as.numeric(x[[nm]][1]))) {
      return(as.numeric(x[[nm]][1]))
    }
  }
  NA_real_
}

get_grs_stat <- function(x) {
  out <- get_first_numeric(x, c("GRS.stat","GRS","statistic","grs.stat"))
  if (!is.na(out)) return(out)
  if (!is.null(x$test) && !is.null(x$test$statistic)) {
    return(as.numeric(x$test$statistic[1]))
  }
  NA_real_
}

get_grs_p <- function(x) {
  out <- get_first_numeric(x, c("p.value","pval","p_value","p"))
  if (!is.na(out)) return(out)
  if (!is.null(x$test) && !is.null(x$test$p.value)) {
    return(as.numeric(x$test$p.value[1]))
  }
  NA_real_
}

# Function: calc_port_alphas()
# 
# For each test portfolio in R_mat, run a regression on the factor matrix F_mat
# and extract the alpha and its Newey-West t-statistic.
calc_port_alphas <- function(R_mat, F_mat, lag = 3) {
  alphas <- rep(NA_real_, ncol(R_mat))
  tvals  <- rep(NA_real_, ncol(R_mat))
  for (i in seq_len(ncol(R_mat))) {
    df <- data.frame(y = R_mat[, i], F_mat)
    fit <- lm(y ~ ., data = df)
    ct  <- lmtest::coeftest(
      fit,
      vcov. = sandwich::NeweyWest(fit, lag = lag, prewhite = FALSE)
    )
    alphas[i] <- ct[1, "Estimate"]
    tvals[i]  <- ct[1, "t value"]
  }
  data.frame(port = colnames(R_mat), alpha = alphas, t_alpha = tvals)
}

# Function: factor_stats()
# 
# Computes descriptive performance statistics for a monthly return series:
# - mean and volatility (monthly)
# - Sharpe ratio (monthly)
# - annualized mean and volatility
# - annualized Sharpe ratio
# - min and max monthly return
# - maximum drawdown
factor_stats <- function(r) {
  r <- r[is.finite(r)]
  if (length(r) < 10) return(data.frame())
  
  m <- mean(r)
  s <- sd(r)
  sharpe_m <- ifelse(s > 0, m / s, NA_real_)
  
  # Annualize monthly return and volatility
  mean_ann <- 12 * m
  vol_ann  <- sqrt(12) * s
  sharpe_a <- ifelse(vol_ann > 0, mean_ann / vol_ann, NA_real_)
  
  # Compute cumulative wealth and drawdown
  cum <- cumprod(1 + r)
  dd  <- cum / cummax(cum) - 1
  max_dd <- min(dd)
  
  data.frame(
    n_months = length(r),
    mean_m = m,
    vol_m = s,
    sharpe_m = sharpe_m,
    mean_ann = mean_ann,
    vol_ann = vol_ann,
    sharpe_ann = sharpe_a,
    min_m = min(r),
    max_m = max(r),
    max_drawdown = max_dd
  )
}

# Function: plot_cum_wealth()
# 
# Converts monthly long-short returns into a cumulative wealth index and plots it.
plot_cum_wealth <- function(ls_df, label) {
  df <- ls_df %>%
    arrange(yyyymm) %>%
    mutate(
      date = as.Date(paste0(yyyymm %/% 100, "-", sprintf("%02d", yyyymm %% 100), "-01")),
      cum = cumprod(1 + ls_ret)
    )
  
  ggplot(df, aes(x = date, y = cum)) +
    geom_line(linewidth = 0.9) +
    theme_bw() +
    labs(
      title = paste0("Cumulative Wealth: EBM (", label, ")"),
      subtitle = "Cumulative product of 1 + monthly long-short return",
      x = NULL,
      y = "Cumulative wealth (start = 1)"
    )
}

# Function: plot_drawdown()
# -------------------------
# Computes and plots the drawdown series of the long-short factor.
plot_drawdown <- function(ls_df, label) {
  df <- ls_df %>%
    arrange(yyyymm) %>%
    mutate(
      date = as.Date(paste0(yyyymm %/% 100, "-", sprintf("%02d", yyyymm %% 100), "-01")),
      cum = cumprod(1 + ls_ret),
      dd  = cum / cummax(cum) - 1
    )
  
  ggplot(df, aes(x = date, y = dd)) +
    geom_line(linewidth = 0.9) +
    theme_bw() +
    labs(
      title = paste0("Drawdown: EBM (", label, ")"),
      subtitle = "Drawdown = cum / cummax(cum) - 1",
      x = NULL,
      y = "Drawdown"
    )
}

# ----------------------------
# 3) CONNECT + TABLE DISCOVERY
# ----------------------------

# Open connection to the SQLite database
con <- dbConnect(SQLite(), DB_PATH, extended_types = TRUE)

# Makes sure the connection is closed automatically when the script finishes
on.exit(dbDisconnect(con), add = TRUE)

# List all tables in the database
tabs <- dbListTables(con)

# Ensure the required tables exist
stopifnot("crsp_monthly" %in% tabs)
stopifnot("crsp_monthly_signal" %in% tabs || "crsp_monthly_signals" %in% tabs)

# Some databases call the signal table "crsp_monthly_signal",
# others call it "crsp_monthly_signals". This chooses the one that exists.
panel_name <- if ("crsp_monthly_signal" %in% tabs) {
  "crsp_monthly_signal"
} else {
  "crsp_monthly_signals"
}

# Read the column names of the chosen signal table
panel_cols <- dbGetQuery(con, sprintf("PRAGMA table_info(%s);", panel_name))$name

# Make sure the essential variables are present
stopifnot(all(c("permno","yyyymm","ebm") %in% panel_cols))

# Choose which return column to use.
# Prefer ret_excess if it exists; otherwise use ret.
ret_col <- if ("ret_excess" %in% panel_cols) {
  "ret_excess"
} else if ("ret" %in% panel_cols) {
  "ret"
} else {
  NA_character_
}

if (is.na(ret_col)) stop("No return column found (expected ret or ret_excess).")

# Check whether exchange and lagged market capitalization are available
has_exchange  <- "exchange" %in% panel_cols
has_mktcaplag <- "mktcap_lag" %in% panel_cols

cat("Using panel table:", panel_name, "\n")
cat("Using return column:", ret_col, "\n")
cat("Has exchange? ", has_exchange, " | Has mktcap_lag? ", has_mktcaplag, "\n", sep = "")

#######################################
# 4) BUILD PRICE SCREEN TABLE
#######################################
# The purpose of this section is to align the date format in crsp_monthly
# with the yyyymm format used in the signal table. Because the date field in
# CRSP may be stored in different formats, the script tries several possible
# conversions and chooses the one that gives the most valid matches.

cands <- list(
  iso_text = "CAST(strftime('%Y%m', m.date) AS INTEGER)",
  text_yyyymm = "
    CASE
      WHEN typeof(m.date)='text' AND length(m.date)=8 THEN CAST(substr(m.date,1,6) AS INTEGER)
      WHEN typeof(m.date)='text' AND length(m.date)=6 THEN CAST(m.date AS INTEGER)
      ELSE NULL
    END
  ",
  int_yyyymmdd = "
    CASE
      WHEN typeof(m.date) IN ('integer','real') AND m.date > 10000000 THEN CAST(m.date/100 AS INTEGER)
      ELSE NULL
    END
  ",
  unix_s = "
    CASE
      WHEN typeof(m.date) IN ('integer','real') THEN CAST(strftime('%Y%m', datetime(m.date,'unixepoch')) AS INTEGER)
      ELSE NULL
    END
  ",
  unix_ms = "
    CASE
      WHEN typeof(m.date) IN ('integer','real') THEN CAST(strftime('%Y%m', datetime(m.date/1000,'unixepoch')) AS INTEGER)
      ELSE NULL
    END
  ",
  days_1970 = "
    CASE
      WHEN typeof(m.date) IN ('integer','real')
        THEN CAST(strftime('%Y%m', date('1970-01-01', printf('+%f days', m.date))) AS INTEGER)
      ELSE NULL
    END
  ",
  excel = "
    CASE
      WHEN typeof(m.date) IN ('integer','real')
        THEN CAST(strftime('%Y%m', date('1899-12-30', printf('+%f days', m.date))) AS INTEGER)
      ELSE NULL
    END
  "
)

# Function: count_matches()
# 
# For each candidate date-mapping rule, count how many observations in the
# signal table can be matched to crsp_monthly by permno and yyyymm.
count_matches <- function(expr) {
  q <- sprintf("
    SELECT COUNT(*) AS matches
    FROM (
      SELECT permno, yyyymm
      FROM %s
      WHERE yyyymm BETWEEN %d AND %d
      LIMIT %d
    ) s
    JOIN crsp_monthly m
      ON s.permno = m.permno
     AND s.yyyymm = (%s);
  ", panel_name, TEST_START, TEST_END, TEST_LIMIT, expr)
  dbGetQuery(con, q)$matches[1]
}

# Apply all candidate mappings and rank them by number of valid matches
match_counts <- data.frame(
  mapping = names(cands),
  matches = sapply(cands, count_matches),
  stringsAsFactors = FALSE
) %>% arrange(desc(matches))

cat("\n--- date->yyyymm mapping candidates (best on top) ---\n")
print(match_counts)

# Choose the best-performing date mapping
best_map  <- match_counts$mapping[1]
best_expr <- cands[[best_map]]

cat("\nBEST mapping selected:", best_map, "\n")

# Stop if no valid mapping could be found
stopifnot(match_counts$matches[1] > 0)

# Create a temporary table that stores permno, yyyymm, and price
# using the best date mapping
dbExecute(con, "DROP TABLE IF EXISTS tmp_prc_yyyymm;")
dbExecute(con, sprintf("
  CREATE TEMP TABLE tmp_prc_yyyymm AS
  SELECT permno, (%s) AS yyyymm, prc
  FROM crsp_monthly m
  WHERE (%s) IS NOT NULL AND prc IS NOT NULL;
", best_expr, best_expr))

# Create an index so the later joins are faster
dbExecute(con, "CREATE INDEX IF NOT EXISTS idx_tmp_prc_permno_yyyymm ON tmp_prc_yyyymm(permno, yyyymm);")

# Open the temporary price table as a dbplyr table
prc_tbl <- tbl(con, "tmp_prc_yyyymm")

#######################################
# 5) RETURNS UNIVERSE
#######################################
# This section defines the set of stock returns that can later be used in the
# holding-period portfolios. At this stage, no EBM sorting is applied yet.

panel_ret <- tbl(con, panel_name) %>%
  transmute(
    permno,
    yyyymm,
    ret = .data[[ret_col]],
    mktcap_lag = if (has_mktcaplag) mktcap_lag else NA_real_
  ) %>%
  filter(
    yyyymm >= SAMPLE_START,
    yyyymm <= SAMPLE_END,
    !is.na(ret)
  ) %>%
  mutate(
    yr = sql("CAST(yyyymm/100 AS INTEGER)"),
    mo = sql("yyyymm - CAST(yyyymm/100 AS INTEGER)*100")
  )

# Merge the return universe with the price table and apply the price screen
ret_univ <- panel_ret %>%
  inner_join(prc_tbl, by = c("permno","yyyymm")) %>%
  filter(abs(prc) > PRICE_MIN)

cat("\nCounts (ret_univ):\n")
print(ret_univ %>% summarise(n = n()) %>% collect())

# Stop if the return universe ended up empty
stopifnot((ret_univ %>% summarise(n = n()) %>% collect())$n[1] > 0)

#######################################
# 6) JUNE EBM SIGNALS
#######################################
# The signal is formed in June and then used for the following 12 months.
# Therefore, this section selects only June observations with non-missing EBM,
# applies the price screen, and stores the sorting sample in memory.

panel_june <- tbl(con, panel_name) %>%
  transmute(
    permno,
    yyyymm,
    ebm,
    exchange = if (has_exchange) exchange else sql("NULL")
  ) %>%
  filter(
    yyyymm >= SAMPLE_START,
    yyyymm <= SAMPLE_END,
    !is.na(ebm)
  ) %>%
  mutate(
    yr = sql("CAST(yyyymm/100 AS INTEGER)"),
    mo = sql("yyyymm - CAST(yyyymm/100 AS INTEGER)*100")
  ) %>%
  filter(mo == START_MONTH) %>%
  inner_join(prc_tbl, by = c("permno","yyyymm")) %>%
  filter(abs(prc) > PRICE_MIN) %>%
  select(permno, yyyymm, yr, ebm, exchange) %>%
  collect()

cat("\n--- Diagnostics: June signal availability ---\n")
cat("Rows in panel_june:", nrow(panel_june), "\n")
cat("First June yyyymm with EBM:", min(panel_june$yyyymm), "\n")
cat("Last  June yyyymm with EBM:", max(panel_june$yyyymm), "\n")

stopifnot(nrow(panel_june) > 0)

#######################################
# 7) BIN CONSTRUCTION
#######################################
# The next step is to sort stocks into deciles based on the June EBM signal.

# Function: make_bins_all()
# 
# This uses all available stocks in each year to form the decile cut-offs.
make_bins_all <- function(df) {
  df %>%
    mutate(signal_signed = ebm * SIGN_DIR) %>%
    group_by(yr) %>%
    mutate(bin = dplyr::ntile(signal_signed, N_BINS)) %>%
    ungroup() %>%
    transmute(
      permno = as.integer(permno),
      formation_year = as.integer(yr),
      bin = as.integer(bin)
    )
}

# Function: make_bins_nyse()
#
# This uses only NYSE stocks to define the breakpoints, then applies those
# breakpoints to the full sample. If exchange information is missing, it
# falls back to the all-stock method.
make_bins_nyse <- function(df) {
  if (!has_exchange) return(make_bins_all(df))
  
  df <- df %>% mutate(signal_signed = ebm * SIGN_DIR)
  
  # Compute NYSE breakpoints for each year
  cuts <- df %>%
    filter(exchange == "NYSE") %>%
    group_by(yr) %>%
    summarise(
      br = list(as.numeric(quantile(
        signal_signed,
        probs = seq(0, 1, by = 1 / N_BINS),
        na.rm = TRUE
      ))),
      .groups = "drop"
    )
  
  # Assign bins using NYSE breakpoints
  df %>%
    left_join(cuts, by = "yr") %>%
    rowwise() %>%
    mutate(
      bin = {
        b <- br
        if (is.null(b) || length(b) < (N_BINS + 1)) {
          NA_integer_
        } else {
          as.integer(cut(signal_signed, breaks = b, include.lowest = TRUE, labels = FALSE))
        }
      }
    ) %>%
    ungroup() %>%
    mutate(bin = if_else(is.na(bin), dplyr::ntile(signal_signed, N_BINS), bin)) %>%
    transmute(
      permno = as.integer(permno),
      formation_year = as.integer(yr),
      bin = as.integer(bin)
    )
}

#######################################
# 8) RUN ONE VERSION
#######################################
# This function takes one set of decile assignments and one weighting method
# and returns:
# - monthly decile returns
# - monthly long-short returns
# - a summary table with mean return and t-statistics

run_version <- function(june_bins, bp_label, weighting) {
  
  # Store the annual June portfolio assignments in a temporary SQLite table
  june_assign <- copy_to(con, june_bins, name = "tmp_june_assign", temporary = TRUE, overwrite = TRUE)
  dbExecute(con, "CREATE INDEX IF NOT EXISTS idx_tmp_june_assign ON tmp_june_assign(permno, formation_year);")
  
  # Match each monthly return observation to the correct formation year:
  # Jul-Dec of year t use formation year t
  # Jan-Jun of year t use formation year t-1
  holdings <- ret_univ %>%
    mutate(formation_year = sql(paste0("CASE WHEN mo <= ", START_MONTH, " THEN yr-1 ELSE yr END"))) %>%
    inner_join(june_assign, by = c("permno" = "permno", "formation_year" = "formation_year"))
  
  # Compute monthly decile returns
  if (weighting == "EW") {
    
    # Equal-weighted portfolios: simple average return inside each decile
    port_rets <- holdings %>%
      group_by(yyyymm, bin) %>%
      summarise(port_ret = mean(ret), .groups = "drop")
    
  } else {
    
    # Value-weighted portfolios: weight by lagged market capitalization
    if (!has_mktcaplag) stop("VW requested, but mktcap_lag is not available in panel table.")
    
    port_rets <- holdings %>%
      filter(!is.na(mktcap_lag), mktcap_lag > 0) %>%
      group_by(yyyymm, bin) %>%
      summarise(
        port_ret = sum(ret * mktcap_lag) / sum(mktcap_lag),
        .groups = "drop"
      )
  }
  
  # Create the monthly long-short return:
  # long = top decile
  # short = bottom decile
  ls_rets <- port_rets %>%
    group_by(yyyymm) %>%
    summarise(
      long_ret  = max(if_else(bin == N_BINS, port_ret, NA_real_)),
      short_ret = max(if_else(bin == 1,      port_ret, NA_real_)),
      .groups = "drop"
    ) %>%
    mutate(ls_ret = long_ret - short_ret) %>%
    filter(!is.na(ls_ret)) %>%
    arrange(yyyymm) %>%
    collect()
  
  # Collect decile returns into memory as well
  port_rets_df <- port_rets %>%
    arrange(yyyymm, bin) %>%
    collect()
  
  # Scale returns if needed
  ls_rets$ls_ret <- auto_scale_vec(ls_rets$ls_ret)
  port_rets_df$port_ret <- auto_scale_vec(port_rets_df$port_ret)
  
  # Compute mean monthly return and t-statistics
  mean_pct <- mean(ls_rets$ls_ret, na.rm = TRUE) * 100
  n_months <- nrow(ls_rets)
  
  t_simple <- mean(ls_rets$ls_ret, na.rm = TRUE) /
    (sd(ls_rets$ls_ret, na.rm = TRUE) / sqrt(n_months))
  
  # Intercept-only regression to get Newey-West t-stat for the mean return
  fit <- lm(ls_ret ~ 1, data = ls_rets)
  t_nw <- lmtest::coeftest(
    fit,
    vcov. = sandwich::NeweyWest(fit, lag = NW_LAG, prewhite = FALSE)
  )[1, "t value"]
  
  summary <- data.frame(
    version = paste0(bp_label, "_", weighting),
    breakpoints = bp_label,
    weighting = weighting,
    signal = "EBM",
    bins = N_BINS,
    formation_month = START_MONTH,
    sample_start_yyyymm = min(ls_rets$yyyymm),
    sample_end_yyyymm   = max(ls_rets$yyyymm),
    n_months = n_months,
    mean_ret_pct = mean_pct,
    t_stat_simple = t_simple,
    t_stat_nw_lag3 = t_nw
  )
  
  cat("\n--- Diagnostics:", summary$version[1], "---\n")
  cat("LS months:", nrow(ls_rets), " | First:", min(ls_rets$yyyymm), " Last:", max(ls_rets$yyyymm), "\n")
  
  list(ls_rets = ls_rets, port_rets = port_rets_df, summary = summary)
}

###########################################
# 9) PART 1: RUN FOUR PORTFOLIO VERSIONS
###########################################

# Create the two sets of breakpoints
bins_all  <- make_bins_all(panel_june)
bins_nyse <- make_bins_nyse(panel_june)

# Run all four combinations of breakpoint method and weighting method
res_all_ew  <- run_version(bins_all,  "ALL",  "EW")
res_all_vw  <- run_version(bins_all,  "ALL",  "VW")
res_nyse_ew <- run_version(bins_nyse, "NYSE", "EW")
res_nyse_vw <- run_version(bins_nyse, "NYSE", "VW")

# Combine the summary rows into one table
results_part1 <- bind_rows(
  res_all_ew$summary,  res_all_vw$summary,
  res_nyse_ew$summary, res_nyse_vw$summary
)

cat("\n=== Part 1 results (ALL/NYSE × EW/VW) ===\n")
print(results_part1)

# Save the replication summary
write.csv(results_part1, file.path(OUT_DIR, "ebm_results_part1.csv"), row.names = FALSE)
saveRDS(results_part1, file.path(OUT_DIR, "ebm_results_part1.rds"))

# Save the full long-short return series for each version
saveRDS(res_all_ew$ls_rets,  file.path(OUT_DIR, "ebm_ls_rets_ALL_EW.rds"))
saveRDS(res_all_vw$ls_rets,  file.path(OUT_DIR, "ebm_ls_rets_ALL_VW.rds"))
saveRDS(res_nyse_ew$ls_rets, file.path(OUT_DIR, "ebm_ls_rets_NYSE_EW.rds"))
saveRDS(res_nyse_vw$ls_rets, file.path(OUT_DIR, "ebm_ls_rets_NYSE_VW.rds"))

#######################################
# 10) PART 1: BENCHMARK COMPARISON
#######################################
# This section compares the replication results to the Table 2 benchmark.

bench_mean <- BENCH_MEAN_RET_PCT
bench_t    <- BENCH_T_STAT

# If an external benchmark file is available, try to read the EBM benchmark
# automatically from that file
if (nzchar(BENCH_FILE) && file.exists(BENCH_FILE) && !dir.exists(BENCH_FILE)) {
  bench_all <- read.csv(BENCH_FILE, stringsAsFactors = FALSE)
  
  acr_col  <- names(bench_all)[grepl("acronym", names(bench_all), ignore.case = TRUE)][1]
  retb_col <- names(bench_all)[grepl("^return$|mean.*return|return.*pct|mean_ret", names(bench_all), ignore.case = TRUE)][1]
  tb_col   <- names(bench_all)[grepl("t.?stat", names(bench_all), ignore.case = TRUE)][1]
  
  if (!is.na(acr_col) && !is.na(retb_col) && !is.na(tb_col)) {
    row <- bench_all[tolower(bench_all[[acr_col]]) == "ebm", , drop = FALSE]
    if (nrow(row) > 0) {
      bench_mean <- as.numeric(row[[retb_col]][1])
      bench_t    <- as.numeric(row[[tb_col]][1])
    }
  }
}

# Add the benchmark and the deviations from the benchmark to the result table
comparison_part1 <- results_part1 %>%
  mutate(
    table2_mean_ret_pct = bench_mean,
    table2_t_stat       = bench_t,
    diff_mean_ret_pct   = mean_ret_pct - bench_mean,
    diff_t_stat_simple  = t_stat_simple - bench_t
  )

cat("\n=== Part 1 vs Table 2 benchmark (manual/CSV) ===\n")
print(comparison_part1)

write.csv(comparison_part1, file.path(OUT_DIR, "ebm_part1_vs_table2.csv"), row.names = FALSE)

#######################################
# 11) PICK BASELINE SERIES
#######################################
# Parts 2-4 require one main version of the factor. This section selects the
# version stored in MAIN_VERSION.

ls_map <- list(
  ALL_EW  = list(ls = res_all_ew$ls_rets,  port = res_all_ew$port_rets),
  ALL_VW  = list(ls = res_all_vw$ls_rets,  port = res_all_vw$port_rets),
  NYSE_EW = list(ls = res_nyse_ew$ls_rets, port = res_nyse_ew$port_rets),
  NYSE_VW = list(ls = res_nyse_vw$ls_rets, port = res_nyse_vw$port_rets)
)

if (!MAIN_VERSION %in% names(ls_map)) {
  stop("MAIN_VERSION must be one of: ", paste(names(ls_map), collapse = ", "))
}

# Baseline long-short return series
ebm_ls_use <- ls_map[[MAIN_VERSION]]$ls %>% select(yyyymm, ls_ret)

# Baseline decile portfolio returns
ebm_ports_use <- ls_map[[MAIN_VERSION]]$port

saveRDS(ebm_ls_use, file.path(OUT_DIR, paste0("ebm_ls_rets_MAIN_", MAIN_VERSION, ".rds")))
saveRDS(ebm_ports_use, file.path(OUT_DIR, paste0("ebm_port_rets_MAIN_", MAIN_VERSION, ".rds")))



#############################################################################
# PART 2: CONSTRUCT & EVALUATE THE FACTOR
#############################################################################

cat("\n==================== PART 2: Factor evaluation (baseline) ====================\n")
cat("Baseline (MAIN_VERSION):", MAIN_VERSION, "\n")

# 2.1 DECILE AVERAGE RETURNS
#
# This checks whether high-EBM portfolios tend to earn higher returns than
# low-EBM portfolios.
decile_means <- ebm_ports_use %>%
  group_by(bin) %>%
  summarise(
    mean_ret_pct = 100 * mean(port_ret, na.rm = TRUE),
    t_simple = mean(port_ret, na.rm = TRUE) /
      (sd(port_ret, na.rm = TRUE) / sqrt(sum(is.finite(port_ret)))),
    .groups = "drop"
  ) %>%
  arrange(bin)

# Compute long-short mean and t-statistic as additional descriptive information
ls_mean_pct <- 100 * mean(ebm_ls_use$ls_ret, na.rm = TRUE)
ls_t_simple <- mean(ebm_ls_use$ls_ret, na.rm = TRUE) /
  (sd(ebm_ls_use$ls_ret, na.rm = TRUE) / sqrt(sum(is.finite(ebm_ls_use$ls_ret))))

# Round for cleaner output
decile_table <- decile_means %>%
  mutate(
    mean_ret_pct = round(mean_ret_pct, 3),
    t_simple = round(t_simple, 2)
  )

cat("\n--- Part 2.1: Mean returns by decile (baseline) ---\n")
print(decile_table)

write.csv(decile_table, file.path(OUT_DIR, paste0("part2_decile_means_", MAIN_VERSION, ".csv")), row.names = FALSE)

# 2.2 LONG-SHORT DESCRIPTIVE STATS
#
ls_stats <- factor_stats(ebm_ls_use$ls_ret)
if (nrow(ls_stats) > 0) {
  ls_stats_out <- ls_stats %>%
    mutate(across(everything(), ~round(.x, 4)))
  cat("\n--- Part 2.2: Long-short performance stats (baseline) ---\n")
  print(ls_stats_out)
  write.csv(ls_stats_out, file.path(OUT_DIR, paste0("part2_ls_stats_", MAIN_VERSION, ".csv")), row.names = FALSE)
}

# 2.3 PLOTS
# 
# Produce:
# - cumulative wealth
# - drawdown
# - average return by decile
p_cum <- plot_cum_wealth(ebm_ls_use, MAIN_VERSION)
p_dd  <- plot_drawdown(ebm_ls_use, MAIN_VERSION)

p_bins <- ggplot(decile_means, aes(x = factor(bin), y = mean_ret_pct)) +
  geom_col() +
  theme_bw() +
  labs(
    title = paste0("Average Return by Decile (", MAIN_VERSION, ")"),
    subtitle = "Deciles formed in June; held Jul..Jun; returns are monthly average within each bin",
    x = "Decile (1 = low signal, 10 = high signal)",
    y = "Mean return (%)"
  )

print(p_cum)
print(p_dd)
print(p_bins)

ggsave(file.path(OUT_DIR, paste0("part2_cum_wealth_", MAIN_VERSION, ".png")), p_cum, width = 9, height = 5, dpi = 200)
ggsave(file.path(OUT_DIR, paste0("part2_drawdown_", MAIN_VERSION, ".png")),  p_dd,  width = 9, height = 5, dpi = 200)
ggsave(file.path(OUT_DIR, paste0("part2_decile_means_", MAIN_VERSION, ".png")), p_bins, width = 8, height = 4.5, dpi = 200)


#############################################################################
# PART 3A: PRICING POWER
#############################################################################
# This part tests whether the EBM factor earns alpha relative to benchmark
# factor models.

cat("\n==================== PART 3A: Pricing power (alphas) =========================\n")

# Ensure factor tables exist
stopifnot("factors_ff_monthly" %in% tabs)
stopifnot("factors_momentum_monthly" %in% tabs)

# Load factor tables into memory
ff  <- tbl(con, "factors_ff_monthly") %>% collect() %>% make_yyyymm()
mom <- tbl(con, "factors_momentum_monthly") %>% collect() %>% make_yyyymm()

# Identify the relevant columns robustly
mktrf_col <- pick_col(names(ff),  c("mktrf","mkt\\.rf","mkt_rf","mkt"), "MKT-RF")
smb_col   <- pick_col(names(ff),  c("^smb$"), "SMB")
hml_col   <- pick_col(names(ff),  c("^hml$"), "HML")
rf_col    <- pick_col(names(ff),  c("^rf$","rfree"), "RF")
mom_col   <- pick_col(names(mom), c("umd","momentum","mom"), "MOM/UMD")

# Keep and rename the relevant Fama-French variables
ff_use <- ff %>%
  transmute(
    yyyymm = as.integer(yyyymm),
    mktrf  = as.numeric(.data[[mktrf_col]]),
    smb    = as.numeric(.data[[smb_col]]),
    hml    = as.numeric(.data[[hml_col]]),
    rf     = as.numeric(.data[[rf_col]])
  ) %>%
  filter(yyyymm >= SAMPLE_START, yyyymm <= SAMPLE_END) %>%
  auto_scale_df_numeric(exclude = "yyyymm")

# Keep and rename the momentum factor
mom_use <- mom %>%
  transmute(
    yyyymm = as.integer(yyyymm),
    mom    = as.numeric(.data[[mom_col]])
  ) %>%
  filter(yyyymm >= SAMPLE_START, yyyymm <= SAMPLE_END) %>%
  auto_scale_df_numeric(exclude = "yyyymm")

# Merge EBM with the benchmark factors
dat_factor <- ebm_ls_use %>%
  left_join(ff_use,  by = "yyyymm") %>%
  left_join(mom_use, by = "yyyymm") %>%
  filter(
    is.finite(ls_ret),
    is.finite(mktrf),
    is.finite(smb),
    is.finite(hml),
    is.finite(mom)
  )

# Estimate alpha under CAPM, FF3, and FF-C4
alpha_capm <- nw_alpha_table("ls_ret", "mktrf", data = dat_factor, lag = NW_LAG, model_name = "CAPM")
alpha_ff3  <- nw_alpha_table("ls_ret", "mktrf + smb + hml", data = dat_factor, lag = NW_LAG, model_name = "FF3")
alpha_ffc4 <- nw_alpha_table("ls_ret", "mktrf + smb + hml + mom", data = dat_factor, lag = NW_LAG, model_name = "FF-C4")

alpha_tbl <- bind_rows(alpha_capm, alpha_ff3, alpha_ffc4)

cat("\n=== Part 3A: Alpha of EBM factor (baseline) ===\n")
print(alpha_tbl)

write.csv(alpha_tbl, file.path(OUT_DIR, "part3A_ebm_alpha_models.csv"), row.names = FALSE)



#############################################################################
# PART 3B: FACTOR AUGMENTATION
#############################################################################
# This part asks whether adding EBM to the standard four-factor model improves
# the pricing of industry portfolios.

cat("\n==================== PART 3B: Factor augmentation (GRS) ======================\n")

# Candidate industry portfolio tables; choose the first one that exists
cand_ports <- c(
  "industries_30_ff_monthly",
  "industries_49_ff_monthly",
  "industries_12_ff_monthly",
  "industries_ff_monthly"
)

TEST_PORT_TABLE <- cand_ports[cand_ports %in% tabs][1]

if (is.na(TEST_PORT_TABLE)) {
  stop("No industry portfolio table found among: ", paste(cand_ports, collapse = ", "))
}

cat("Using test portfolios table:", TEST_PORT_TABLE, "\n")

# Load the portfolio table
ports <- tbl(con, TEST_PORT_TABLE) %>% collect() %>% make_yyyymm()

# Identify portfolio return columns:
# keep all numeric columns except date keys
key_cols <- intersect(names(ports), c("yyyymm","month","date"))
port_cols <- setdiff(names(ports), key_cols)
port_cols <- port_cols[sapply(ports[port_cols], is.numeric)]

# Keep only sample-period data and scale if necessary
ports_base <- ports %>%
  transmute(yyyymm = as.integer(yyyymm), across(all_of(port_cols), as.numeric)) %>%
  filter(yyyymm >= min(dat_factor$yyyymm), yyyymm <= max(dat_factor$yyyymm)) %>%
  auto_scale_df_numeric(exclude = "yyyymm")

# Merge industry portfolios with factor data and EBM
ports_use <- ports_base %>%
  left_join(ff_use %>% select(yyyymm, mktrf, smb, hml, rf), by = "yyyymm") %>%
  left_join(mom_use %>% select(yyyymm, mom), by = "yyyymm") %>%
  left_join(ebm_ls_use %>% select(yyyymm, ls_ret), by = "yyyymm")

# If the industry returns are not already excess returns, subtract RF
if (!PORT_RET_ARE_EXCESS) {
  for (pc in port_cols) ports_use[[pc]] <- ports_use[[pc]] - ports_use$rf
}

# Build the return matrix and factor matrices for the GRS test
R_mat      <- as.matrix(ports_use[, port_cols, drop = FALSE])
F_ffc4     <- as.matrix(ports_use[, c("mktrf","smb","hml","mom"), drop = FALSE])
F_ffc4_ebm <- as.matrix(ports_use[, c("mktrf","smb","hml","mom","ls_ret"), drop = FALSE])

# Keep only complete observations
keep <- complete.cases(R_mat, F_ffc4, F_ffc4_ebm)
R_mat      <- R_mat[keep, , drop = FALSE]
F_ffc4     <- F_ffc4[keep, , drop = FALSE]
F_ffc4_ebm <- F_ffc4_ebm[keep, , drop = FALSE]

cat("GRS dims: R (T x N) =", nrow(R_mat), "x", ncol(R_mat), "\n")

# Run the GRS tests for the two competing models
grs_ffc4 <- GRS.test(R_mat, F_ffc4)
grs_aug  <- GRS.test(R_mat, F_ffc4_ebm)

# Extract test statistic and p-value robustly
grs_stat_ffc4 <- get_grs_stat(grs_ffc4)
grs_p_ffc4    <- get_grs_p(grs_ffc4)
grs_stat_aug  <- get_grs_stat(grs_aug)
grs_p_aug     <- get_grs_p(grs_aug)

# If extraction fails, print debugging information and stop
if (any(is.na(c(grs_stat_ffc4, grs_p_ffc4, grs_stat_aug, grs_p_aug)))) {
  cat("\n--- DEBUG: names(grs_ffc4) ---\n"); print(names(grs_ffc4))
  cat("\n--- DEBUG: str(grs_ffc4, max.level = 2) ---\n"); str(grs_ffc4, max.level = 2)
  cat("\n--- DEBUG: names(grs_aug) ---\n"); print(names(grs_aug))
  cat("\n--- DEBUG: str(grs_aug, max.level = 2) ---\n"); str(grs_aug, max.level = 2)
  stop("Could not extract GRS stat/p-value (see debug output above).")
}

# Create a compact GRS summary table
grs_tbl <- data.frame(
  model    = c("FF-C4", "FF-C4 + EBM"),
  GRS_stat = c(grs_stat_ffc4, grs_stat_aug),
  p_value  = c(grs_p_ffc4,    grs_p_aug),
  T = nrow(R_mat),
  N = ncol(R_mat),
  K = c(ncol(F_ffc4), ncol(F_ffc4_ebm))
)

cat("\n=== Part 3B: GRS summary ===\n")
print(grs_tbl)

write.csv(grs_tbl, file.path(OUT_DIR, "part3B_grs_summary.csv"), row.names = FALSE)

# PORTFOLIO-SPECIFIC ALPHAS
# 
# Compute alphas for each industry portfolio under both factor models.
alphas_ffc4 <- calc_port_alphas(R_mat, F_ffc4, lag = NW_LAG) %>%
  mutate(model = "FF-C4")

alphas_aug <- calc_port_alphas(R_mat, F_ffc4_ebm, lag = NW_LAG) %>%
  mutate(model = "FF-C4 + EBM")

write.csv(alphas_ffc4, file.path(OUT_DIR, "part3B_alphas_industries_ffc4.csv"), row.names = FALSE)
write.csv(alphas_aug,  file.path(OUT_DIR, "part3B_alphas_industries_ffc4_plus_ebm.csv"), row.names = FALSE)

# Summarise the alpha diagnostics:
# - mean absolute alpha
# - share of significant alphas at the 5% level
alpha_diag <- bind_rows(alphas_ffc4, alphas_aug) %>%
  group_by(model) %>%
  summarise(
    mean_abs_alpha = mean(abs(alpha), na.rm = TRUE),
    share_sig_5pct = mean(abs(t_alpha) >= 1.96, na.rm = TRUE),
    .groups = "drop"
  )

print(alpha_diag)

write.csv(alpha_diag, file.path(OUT_DIR, "part3B_alpha_diagnostics.csv"), row.names = FALSE)

#############################################################################
# PART 4: FACTOR COMPETITION
#############################################################################
# This part examines how much overlap exists between EBM and the benchmark
# factors. It does this through:
# - correlations
# - a spanning regression
# - reverse regressions

cat("\n==================== PART 4: Factor competition =============================\n")

# Build the common factor dataset
comp_df <- dat_factor %>%
  transmute(
    yyyymm = as.integer(yyyymm),
    ebm    = auto_scale_vec(as.numeric(ls_ret)),
    mktrf  = auto_scale_vec(as.numeric(mktrf)),
    smb    = auto_scale_vec(as.numeric(smb)),
    hml    = auto_scale_vec(as.numeric(hml)),
    mom    = auto_scale_vec(as.numeric(mom))
  ) %>%
  filter(
    is.finite(ebm),
    is.finite(mktrf),
    is.finite(smb),
    is.finite(hml),
    is.finite(mom)
  ) %>%
  arrange(yyyymm)

cat("T (months):", nrow(comp_df), " | Start:", min(comp_df$yyyymm), " End:", max(comp_df$yyyymm), "\n")

# 4.1 CORRELATIONS
# 
# Pairwise correlation function that also computes a t-statistic and p-value
pair_corr <- function(x, y) {
  ok <- is.finite(x) & is.finite(y)
  n  <- sum(ok)
  r  <- cor(x[ok], y[ok])
  t  <- r * sqrt((n - 2) / (1 - r^2))
  p  <- 2 * pt(-abs(t), df = n - 2)
  c(r = r, n = n, p = p)
}

vars <- c("ebm","mktrf","smb","hml","mom")

# Compute all pairwise correlations among EBM and the benchmark factors
corr_long <- do.call(rbind, lapply(1:(length(vars)-1), function(i) {
  do.call(rbind, lapply((i+1):length(vars), function(j) {
    out <- pair_corr(comp_df[[vars[i]]], comp_df[[vars[j]]])
    data.frame(
      var1 = vars[i],
      var2 = vars[j],
      corr = unname(out["r"]),
      n    = unname(out["n"]),
      pval = unname(out["p"]),
      row.names = NULL
    )
  }))
})) %>% as.data.frame() %>%
  mutate(
    corr = round(corr, 3),
    pval = signif(pval, 3)
  )

cat("\n=== Part 4.1: Correlations (EBM vs FF factors) ===\n")
print(corr_long)

write.csv(corr_long, file.path(OUT_DIR, "part4_factor_competition_correlations.csv"), row.names = FALSE)

# 4.2 SPANNING REGRESSION
#
# Regress EBM on the four benchmark factors:
# if EBM is fully explained by them, then it is spanned.
fit_span <- lm(ebm ~ mktrf + smb + hml + mom, data = comp_df)

ct_span <- lmtest::coeftest(
  fit_span,
  vcov. = sandwich::NeweyWest(fit_span, lag = NW_LAG, prewhite = FALSE)
)

span_tbl <- data.frame(
  term     = rownames(ct_span),
  estimate = ct_span[, "Estimate"],
  se_nw    = ct_span[, "Std. Error"],
  t_nw     = ct_span[, "t value"],
  p_value  = ct_span[, "Pr(>|t|)"],
  row.names = NULL
) %>%
  mutate(
    estimate = round(estimate, 4),
    se_nw    = round(se_nw, 4),
    t_nw     = round(t_nw, 2),
    p_value  = signif(p_value, 3)
  )

span_summary <- data.frame(
  model = "EBM ~ FF-C4",
  T = nobs(fit_span),
  R2 = round(summary(fit_span)$r.squared, 3),
  adj_R2 = round(summary(fit_span)$adj.r.squared, 3)
)

cat("\n=== Part 4.2: Spanning regression (EBM on FF-C4), NW(", NW_LAG, ") ===\n", sep = "")
print(span_tbl)
print(span_summary)

write.csv(span_tbl,     file.path(OUT_DIR, "part4_spanning_coeffs_ebm_on_ffc4.csv"), row.names = FALSE)
write.csv(span_summary, file.path(OUT_DIR, "part4_spanning_summary_ebm_on_ffc4.csv"), row.names = FALSE)

# 4.3 REVERSE REGRESSIONS
# 
# Regress each benchmark factor on the remaining factors plus EBM.
# The coefficient on EBM shows whether EBM helps explain that factor.
reverse_one <- function(dep) {
  others <- setdiff(c("mktrf","smb","hml","mom"), dep)
  rhs <- paste(c("ebm", others), collapse = " + ")
  fml <- as.formula(paste(dep, "~", rhs))
  
  fit <- lm(fml, data = comp_df)
  ct  <- lmtest::coeftest(
    fit,
    vcov. = sandwich::NeweyWest(fit, lag = NW_LAG, prewhite = FALSE)
  )
  
  data.frame(
    dep_factor = dep,
    beta_ebm   = unname(ct["ebm", "Estimate"]),
    t_ebm_nw   = unname(ct["ebm", "t value"]),
    p_ebm      = unname(ct["ebm", "Pr(>|t|)"]),
    R2         = summary(fit)$r.squared,
    T          = nobs(fit),
    row.names = NULL
  )
}

rev_tbl <- bind_rows(lapply(c("mktrf","smb","hml","mom"), reverse_one)) %>%
  mutate(
    beta_ebm = round(beta_ebm, 4),
    t_ebm_nw = round(t_ebm_nw, 2),
    p_ebm    = signif(p_ebm, 3),
    R2       = round(R2, 3)
  )

cat("\n=== Part 4.3: Reverse regressions (FF factor on FF others + EBM) ===\n")
print(rev_tbl)

write.csv(rev_tbl, file.path(OUT_DIR, "part4_reverse_regressions_ff_on_ebm.csv"), row.names = FALSE)



#############################################################################
# TABLES FOR PAPER
#############################################################################
# This final section creates a cleaner benchmark-comparison table

cat("\n\n==================== PRETTY OUTPUT (COPY INTO ASSIGNMENT) ====================\n")

# Create a benchmark row so that the benchmark appears in the same table
# as the four replication versions
benchmark_row <- data.frame(
  version = "Benchmark_Table2",
  sample_start_yyyymm = NA_integer_,
  sample_end_yyyymm   = NA_integer_,
  n_months            = NA_integer_,
  mean_ret_pct        = bench_mean,
  t_stat_simple       = bench_t,
  t_stat_nw_lag3      = NA_real_
)

# Combine the four replication versions and the benchmark row
tab_part1 <- bind_rows(
  results_part1 %>%
    select(
      version,
      sample_start_yyyymm,
      sample_end_yyyymm,
      n_months,
      mean_ret_pct,
      t_stat_simple,
      t_stat_nw_lag3
    ),
  benchmark_row
) %>%
  mutate(
    mean_ret_pct   = round(mean_ret_pct, 3),
    t_stat_simple  = round(t_stat_simple, 2),
    t_stat_nw_lag3 = round(t_stat_nw_lag3, 2)
  ) %>%
  rename(
    Version = version,
    `Start (yyyymm)` = sample_start_yyyymm,
    `End (yyyymm)` = sample_end_yyyymm,
    `N months` = n_months,
    `Mean return (%)` = mean_ret_pct,
    `t-stat (simple)` = t_stat_simple,
    `t-stat NW(3)` = t_stat_nw_lag3
  )

print(
  kable(
    tab_part1,
    caption = "Part 1: EBM long-short replication (ALL/NYSE × EW/VW) with Table 2 benchmark"
  ) %>%
    kable_styling(full_width = FALSE, bootstrap_options = c("striped","condensed")) %>%
    column_spec(1, bold = TRUE)
)

write.csv(tab_part1, file.path(OUT_DIR, "part1_pretty_table_with_benchmark.csv"), row.names = FALSE)

#############################################################################
# END OF SCRIPT
#############################################################################
cat("\nDone. All output files were written to:", OUT_DIR, "\n")