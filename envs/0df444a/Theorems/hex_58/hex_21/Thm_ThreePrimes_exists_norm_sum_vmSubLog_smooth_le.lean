-- Prove2me | Theorems.hex_58.hex_21.Thm_ThreePrimes_exists_norm_sum_vmSubLog_smooth_le
-- name    : ThreePrimes.exists_norm_sum_vmSubLog_smooth_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:37.313988+00:00
-- url     : https://prove2.me/theorems/58218470-2bae-5105-813a-8fe8b3657ba1
-- title:
--   A smoothed sum of (Λ(n) − 1)(log n)^k
-- statement:
--   Let $v_k(n) = (\Lambda(n) - 1)(\log n)^k$ (`vmSubLog`). For $k \in \mathbb N$ there are $C > 0$ and $y_0$ with
--   $$\Big|\sum_{1 \le n \le y} v_k(n)\Big(1 - \frac ny\Big)\Big| \le C\,y\,(\log y)^{7(k+1)/8}$$
--   for all $y \ge y_0$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PNTSums.lean#L31-L143

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_sum_vmSubLog_smooth_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmSubLog k n * ((1 - n / y : ℝ) : ℂ)‖
        ≤ C * y * (Real.log y ^ (7 / 8 : ℝ)) ^ (k + 1) := by sorry
