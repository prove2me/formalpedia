-- Prove2me | Theorems.hex_84.hex_fc.Thm_Noba2021_Bridges_cashCumulativeUnitBound
-- name    : Noba2021.Bridges.cashCumulativeUnitBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:09:45.743919+00:00
-- url     : https://prove2.me/theorems/84fcd4d0-a223-5cd3-8878-b6ac2e985ac9
-- title:
--   Discounted cash bounded by discounted unit cumulative values
-- statement:
--   A countable covering of nonnegative time gives the discounted cash estimate from unit cumulative values.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashCumulativeUnitBound (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 ≤ q) :
    discountedIntegral q A ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-q*(n:ℝ))) * ENNReal.ofReal (A ((n:ℝ≥0)+1)) := by sorry
