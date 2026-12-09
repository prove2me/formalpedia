-- Prove2me | Theorems.hex_af.hex_b4.Thm_Noba2021_Bridges_bvPositiveDriftImmediatePassage
-- name    : Noba2021.Bridges.bvPositiveDriftImmediatePassage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:33:52.753523+00:00
-- url     : https://prove2.me/theorems/afb4f9c9-fa98-50ed-b468-13892ecabd03
-- title:
--   Positive effective finite-variation drift makes upper passage immediate
-- statement:
--   The small-time rescaled law converges to the positive drift by the characteristic exponent and Lévy convergence, yielding immediate strict upper passage.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f7.hex_a4.Thm_Noba2021_Bridges_bvUncompensatedMarginalChar
import Theorems.hex_e6.hex_89.Thm_Noba2021_Bridges_finiteVariationScaledJumpExponentLimit
import Theorems.hex_89.hex_19.Thm_Noba2021_Bridges_scaledPositiveLimitGivesRegularity
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.bvPositiveDriftImmediatePassage {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (hDrift : 0 < M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)) :
    ∀ᵐ ω ∂P, firstAbove M.X 0 ω=0 := by sorry
