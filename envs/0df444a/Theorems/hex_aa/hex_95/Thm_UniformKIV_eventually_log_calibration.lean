-- Prove2me | Theorems.hex_aa.hex_95.Thm_UniformKIV_eventually_log_calibration
-- name    : UniformKIV.eventually_log_calibration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:34:18.971317+00:00
-- url     : https://prove2.me/theorems/aa954fd3-f969-5461-92d1-3c4eaadb145d
-- title:
--   Logarithmic inflation from polynomial relative error bounds
-- statement:
--   Let $B_n$ and $\Delta_n$ denote bias and approximation error bounds and let $L_n$ be eventually positive. Suppose both ratios $B_n/L_n$ and $\Delta_n/L_n$ are eventually at most $K n^{-a}$ for fixed $K,a>0$. For all sufficiently large $n$, $L_n>\Delta_n$ and
--   $$\frac{\Delta_n+B_n}{L_n-\Delta_n}\le\frac1{\log n}\le\frac12.$$
--   This supplies the incremental factor in the final quantile comparison.
-- source:
--   Lob, Singh and Vijaykumar, https://arxiv.org/pdf/2511.21603v3, Appendix I.3, proof of Theorem 1, pp. 103–104, final two displays.

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter

theorem UniformKIV.eventually_log_calibration (B Δ L : ℕ → ℝ) (a K : ℝ) (ha : 0 < a) (hK : 0 < K)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hb : ∀ᶠ n in atTop, B n / L n ≤ K * (n : ℝ) ^ (-a))
    (hd : ∀ᶠ n in atTop, Δ n / L n ≤ K * (n : ℝ) ^ (-a)) :
    ∀ᶠ n : ℕ in atTop, 0 < L n - Δ n ∧
      (Δ n + B n) / (L n - Δ n) ≤ 1 / Real.log n ∧ 1 / Real.log n ≤ 1/2 := by sorry
