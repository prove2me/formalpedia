-- Prove2me | Theorems.hex_59.hex_82.Thm_Noba2021_Bridges_boundedCumulativeCash
-- name    : Noba2021.Bridges.boundedCumulativeCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:31:05.567964+00:00
-- url     : https://prove2.me/theorems/5982c288-5083-5a18-94e5-a603066f111d
-- title:
--   Discounted cash bounded by total payout
-- statement:
--   Discounted nonnegative cash never exceeds a uniform cumulative cash bound.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.boundedCumulativeCash (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (q B : ℝ) (hq : 0 ≤ q) (hb : ∀ t, A t ≤ B) :
    discountedIntegral q A ≤ ENNReal.ofReal B := by sorry
