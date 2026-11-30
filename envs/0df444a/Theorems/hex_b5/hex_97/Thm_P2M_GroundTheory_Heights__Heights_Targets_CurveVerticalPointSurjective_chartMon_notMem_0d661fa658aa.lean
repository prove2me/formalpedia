-- Prove2me | Theorems.hex_b5.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_chartMon_notMem_0d661fa658aa
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_chartMon_notMem_0d661fa658aa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:22.129056+00:00
-- url     : https://prove2.me/theorems/b59792a5-a7be-559f-8065-b25f52a28626
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective chart Mon not Mem 0d661fa658aa: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective chart Mon not Me
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective chart Mon not Mem 0d661fa658aa construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective chart Mon not Mem 0d661fa658aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L49-L54

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_30.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MemMCoordIdealIff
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo HilbertSamuel.SectionBounded
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointSurjective
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_chartMon_notMem_0d661fa658aa {Q : Ideal (MRing ι)} (hQ : Q.IsPrime) {c : ∀ k, ι k}
    (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ Q) (n : K → ℕ) : chartMon c n ∉ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointSurjective».«chartMon_notMem» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_chartMon_notMem_0d661fa658aa
