-- Prove2me | Theorems.hex_77.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalIndex_genIndex_eq_card_c453a1d4df67
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalIndex_genIndex_eq_card_c453a1d4df67
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:38:13.722186+00:00
-- url     : https://prove2.me/theorems/77ad0e2f-2a51-594a-9c8a-1b2a055d78e3
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Index gen Index eq card c453a1d4df67: P2 M Ground Theory Heights  Heights Targets Curve Vertical Index gen Index eq card c453a1d4df67
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Index gen Index eq card c453a1d4df67 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Index gen Index eq card c453a1d4df67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveVertIndex.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveVertIndex.lean#L33-L40

import Mathlib
import Definitions.hex_6e.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndexSteps
import Definitions.hex_3a.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLogCardLength
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_42.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveVertIndex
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalIndex
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalIndex_genIndex_eq_card_c453a1d4df67 (y : (Σ k, ι k) → Ω) (a : K → ℤ) {x : Ω} (hx : x ∈ curveSectionMod y a) :
    genIndex (chartLat y a 1) (curveMul y x) = Nat.card (curveSectionQuot y a x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalIndex».«genIndex_eq_card» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalIndex_genIndex_eq_card_c453a1d4df67
