-- Prove2me | Theorems.hex_4d.hex_2c.Thm_Noba2021_Bridges_initialAtomDiscountShift
-- name    : Noba2021.Bridges.initialAtomDiscountShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:50:33.978894+00:00
-- url     : https://prove2.me/theorems/4d2c65a7-5e04-5a73-a624-783f0021df90
-- title:
--   Discounted cash shift at zero
-- statement:
--   A constant increment to cumulative cash is an undiscounted initial atom in the total discounted cash.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_63.hex_ec.Thm_Noba2021_Bridges_initialAtomPolicyShift
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.initialAtomDiscountShift (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) (q c : ℝ) (hc : 0 ≤ c) :
    discountedIntegral q (fun t => A t + c) = discountedIntegral q A + ENNReal.ofReal c := by sorry
