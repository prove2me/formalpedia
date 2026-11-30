-- Prove2me | Theorems.hex_7e.hex_08.Thm_LL_GaussTail40_1127_negative_bottom_gaussian_lower_window_high_small_delta_series_majorant_tail
-- name    : LL_GaussTail40_1127.negative_bottom_gaussian_lower_window_high_small_delta_series_majorant_tail
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-27T12:27:22.456852+00:00
-- url     : https://prove2.me/theorems/7e089876-5a6c-453e-ac6f-ddf50c8db071
-- title:
--   The small-twist majorant series converges with tail at most $10^{-4}$ after forty terms
-- statement:
--   With $b_n=\frac{\pi^n}{n!}\,2^{(n+1/2)/2-1}\,\Gamma\!\big(\tfrac{n+1/2}2\big)$, the series $\sum_{n\ge0}b_n$ is summable and $\sum_{n\ge0}b_{n+40}\le\frac1{10000}$.
-- source:
--   H. A. Helfgott, Major arcs for Goldbach's problem, arXiv:1305.2897, page 43, the proof of display (4.43).

import Mathlib

open Real

namespace LL_GaussTail40_1127
theorem negative_bottom_gaussian_lower_window_high_small_delta_series_majorant_tail :
    Summable (fun n : ℕ => π ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) *
        Real.Gamma (((1 / 2 : ℝ) + n) / 2))) ∧
      ∑' n : ℕ, π ^ (n + 40) / ((n + 40).factorial : ℝ) *
          ((2 : ℝ) ^ (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2 - 1) *
            Real.Gamma (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2)) ≤ 1 / 10000 := by sorry
end LL_GaussTail40_1127
