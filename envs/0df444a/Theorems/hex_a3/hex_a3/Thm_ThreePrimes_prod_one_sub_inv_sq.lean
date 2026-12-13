-- Prove2me | Theorems.hex_a3.hex_a3.Thm_ThreePrimes_prod_one_sub_inv_sq
-- name    : ThreePrimes.prod_one_sub_inv_sq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:59.716653+00:00
-- url     : https://prove2.me/theorems/a3a328d8-f8c5-5062-b3b4-7eb82e80f81c
-- title:
--   A telescoping product
-- statement:
--   For $K \ge 1$, $\prod_{m = 2}^{K} (1 - 1/m^2) = (K + 1)/(2K)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean#L145-L158

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.prod_one_sub_inv_sq (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Icc 2 K, (1 - 1 / (m : ℝ) ^ 2) = ((K : ℝ) + 1) / (2 * K) := by sorry
