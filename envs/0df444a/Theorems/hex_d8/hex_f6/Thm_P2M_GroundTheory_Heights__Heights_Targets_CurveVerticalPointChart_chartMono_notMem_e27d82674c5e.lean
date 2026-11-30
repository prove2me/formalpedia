-- Prove2me | Theorems.hex_d8.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartMono_notMem_e27d82674c5e
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartMono_notMem_e27d82674c5e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:43.965129+00:00
-- url     : https://prove2.me/theorems/d8f6d4c1-25a1-5335-b040-6d416ca1117f
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart Mono not Mem e27d82674c5e: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart Mono not Mem e27d82
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart Mono not Mem e27d82674c5e construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart Mono not Mem e27d82674c5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L59-L65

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartMono_notMem_e27d82674c5e {W : Ideal (MRing ι)} (hWp : W.IsPrime) {c : ∀ k, ι k}
    (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ W) (e : K → ℕ) :
    HilbertSamuel.SmallSectionsNonzero.chartMono c e ∉ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointChart».«chartMono_notMem» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartMono_notMem_e27d82674c5e
