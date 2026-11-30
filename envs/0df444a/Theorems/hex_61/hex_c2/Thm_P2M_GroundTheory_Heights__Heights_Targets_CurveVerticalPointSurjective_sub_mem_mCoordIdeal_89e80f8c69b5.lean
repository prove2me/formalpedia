-- Prove2me | Theorems.hex_61.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_sub_mem_mCoordIdeal_89e80f8c69b5
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_sub_mem_mCoordIdeal_89e80f8c69b5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:27.992136+00:00
-- url     : https://prove2.me/theorems/61c24d9d-f821-5780-b19e-a2f249a34235
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective sub mem m Coord Ideal 89e80f8c69b5: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective sub mem m Co
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective sub mem m Coord Ideal 89e80f8c69b5 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective sub mem m Coord Ideal 89e80f8c69b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L30-L33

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_sub_mem_mCoordIdeal_89e80f8c69b5 {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) {f g : MRing ι} {d : K → ℕ}
    (hf : IsMultiHomog f d) (hg : IsMultiHomog g d) (h : aeval y f = aeval y g) :
    f - g ∈ mCoordIdeal y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointSurjective».«sub_mem_mCoordIdeal» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_sub_mem_mCoordIdeal_89e80f8c69b5
