-- Prove2me | Theorems.hex_9f.hex_0e.Thm_ThreePrimes_norm_sum_log_e_le_aux
-- name    : ThreePrimes.norm_sum_log_e_le_aux
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:47.627602+00:00
-- url     : https://prove2.me/theorems/9f0efc3f-94b2-5f78-a9b5-3c51310a5605
-- title:
--   Partial summation with log n weights
-- statement:
--   Let $X \in \mathbb N$, $\beta \in \mathbb R$, and suppose $\big|\sum_{0 \le n < m} e(n\beta)\big| \le B$ for all $m \le X + 1$. Then
--   $$\Big|\sum_{1 \le n \le X} \log n\; e(n\beta)\Big| \le 2B\log(X + 1).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ExpSums.lean#L52-L86

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.norm_sum_log_e_le_aux (X : ℕ) (β : ℝ) {B : ℝ}
    (hB : ∀ m, m ≤ X + 1 → ‖∑ n ∈ range m, eC (n * β)‖ ≤ B) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ ≤ B * (2 * Real.log (X + 1)) := by sorry
