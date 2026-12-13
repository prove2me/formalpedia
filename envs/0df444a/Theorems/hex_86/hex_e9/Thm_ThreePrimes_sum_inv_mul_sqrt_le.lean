-- Prove2me | Theorems.hex_86.hex_e9.Thm_ThreePrimes_sum_inv_mul_sqrt_le
-- name    : ThreePrimes.sum_inv_mul_sqrt_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:59.421771+00:00
-- url     : https://prove2.me/theorems/86e9bbe7-956a-50f9-8013-b29dadd3c310
-- title:
--   The tail of Σ q^(−3/2)
-- statement:
--   For $P \ge 1$ and every $K$, $\sum_{P < q \le K} q^{-3/2} \le 2/\sqrt P$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean#L212-L243

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sum_inv_mul_sqrt_le (P : ℕ) (hP : 1 ≤ P) (K : ℕ) :
    ∑ q ∈ Ioc P K, 1 / ((q : ℝ) * Real.sqrt q) ≤ 2 / Real.sqrt P := by sorry
