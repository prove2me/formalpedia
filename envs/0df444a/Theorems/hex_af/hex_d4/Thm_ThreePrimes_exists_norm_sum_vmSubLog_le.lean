-- Prove2me | Theorems.hex_af.hex_d4.Thm_ThreePrimes_exists_norm_sum_vmSubLog_le
-- name    : ThreePrimes.exists_norm_sum_vmSubLog_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:26.611009+00:00
-- url     : https://prove2.me/theorems/afd4cdcb-4f33-5bf4-910f-9178e3034f1f
-- title:
--   Unsmoothing the sum of (Λ(n) − 1)(log n)^k
-- statement:
--   Let $v_k(n) = (\Lambda(n) - 1)(\log n)^k$ (`vmSubLog`). For $k \in \mathbb N$ there are $C > 0$ and $y_1$ with
--   $$\Big|\sum_{1 \le n \le y} v_k(n)\Big| \le C\,y\,(\log y)^{15(k+1)/16}$$
--   for all $y \ge y_1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PNTSums.lean#L160-L268

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_sum_vmSubLog_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∃ y₁ : ℝ, ∀ y : ℝ, y₁ ≤ y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmSubLog k n‖ ≤ C * y * (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) := by sorry
