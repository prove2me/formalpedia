-- Prove2me | Theorems.hex_8b.hex_f5.Thm_ThreePrimes_exists_norm_LSeries_logPow_le
-- name    : ThreePrimes.exists_norm_LSeries_logPow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:25.742914+00:00
-- url     : https://prove2.me/theorems/8bf5e6a2-292e-50d9-9d42-7ee6b200b182
-- title:
--   Σ (log n)^j n^(−s) away from the real axis
-- statement:
--   For $j \in \mathbb N$ there is $C > 0$ with
--   $$\Big|\sum_n \frac{(\log n)^j}{n^s}\Big| \le C(1 + \log|s|)^{j+1}$$
--   for all $\operatorname{Re} s > 1$, $|\operatorname{Im} s| \ge 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ZetaLogSeries.lean#L172-L386

import Mathlib
import Definitions.hex_fc.hex_25.Def_TP_ThreePrimes_ZetaLogSeries

open Finset Filter Topology
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_LSeries_logPow_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 1 < s.re → 1 ≤ |s.im| →
      ‖LSeries (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ C * (1 + Real.log ‖s‖) ^ (j + 1) := by sorry
