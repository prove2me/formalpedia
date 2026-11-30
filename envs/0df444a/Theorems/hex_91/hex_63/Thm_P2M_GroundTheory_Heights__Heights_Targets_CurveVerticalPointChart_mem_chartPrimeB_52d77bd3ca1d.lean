-- Prove2me | Theorems.hex_91.hex_63.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_chartPrimeB_52d77bd3ca1d
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_chartPrimeB_52d77bd3ca1d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:21:36.053773+00:00
-- url     : https://prove2.me/theorems/9163c4b6-c6f4-5a78-be21-69d837a30e25
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart mem chart Prime B 52d77bd3ca1d: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart mem chart Prime B 52d77bd3
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart mem chart Prime B 52d77bd3ca1d construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart mem chart Prime B 52d77bd3ca1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L134-L136

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_43.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveVerticalPointChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_chartPrimeB_52d77bd3ca1d {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} {W : Ideal (MRing ι)}
    {hyc : ∀ k, y ⟨k, c k⟩ ≠ 0} {b : curveRing y} : b ∈ chartPrimeB y c W hyc ↔ (b : Ω) ∈ chartPrime y c W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointChart».«mem_chartPrimeB» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_chartPrimeB_52d77bd3ca1d
