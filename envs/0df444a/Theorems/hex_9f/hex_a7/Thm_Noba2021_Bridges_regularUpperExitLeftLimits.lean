-- Prove2me | Theorems.hex_9f.hex_a7.Thm_Noba2021_Bridges_regularUpperExitLeftLimits
-- name    : Noba2021.Bridges.regularUpperExitLeftLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:10.777769+00:00
-- url     : https://prove2.me/theorems/9fa71647-6b69-532b-8d8a-a2569c8a019f
-- title:
--   Left limits of the two exit transforms at a regular upper boundary
-- statement:
--   Upper regularity makes the upper stop approach zero. The competing lower stop is bounded away from zero from an interior benchmark, so the two discounted exit transform limits follow.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_15.hex_4f.Thm_Noba2021_Bridges_passageRightContinuousInLevel
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.regularUpperExitLeftLimits {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0<q) (ha : 0<a)
    (hUp : ∀ᵐ ω ∂P, firstAbove M.X 0 ω=0) :
    Tendsto (phiUp M q a) (𝓝[<] a) (𝓝 1) ∧ Tendsto (phiDown M q a) (𝓝[<] a) (𝓝 0) := by sorry
