-- Prove2me | Theorems.hex_63.hex_ec.Thm_Noba2021_Bridges_initialAtomPolicyShift
-- name    : Noba2021.Bridges.initialAtomPolicyShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:44:54.37098+00:00
-- url     : https://prove2.me/theorems/63ec1635-a0b1-5772-8d78-d62650bb5891
-- title:
--   Cash shift adds a Stieltjes atom at time zero
-- statement:
--   Increasing every cumulative cash value by a nonnegative constant adds only the corresponding atom at zero to the cash measure.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.initialAtomPolicyShift (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) (c : ℝ) (hc : 0 ≤ c) :
    pathMeasure (fun t => A t + c) = pathMeasure A + ENNReal.ofReal c • Measure.dirac (0:ℝ) := by sorry
