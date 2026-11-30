-- Prove2me | Theorems.hex_d6.hex_61.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_ringHom_aeval_a04587f19b09
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_ringHom_aeval_a04587f19b09
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:57.336337+00:00
-- url     : https://prove2.me/theorems/d6611979-cd9f-42bb-910e-49ddc8c0fdcf
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective ring Hom aeval a04587f19b09: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective ring Hom aeval a045
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective ring Hom aeval a04587f19b09 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective ring Hom aeval a04587f19b09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L18-L23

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_ringHom_aeval_a04587f19b09 {A A' : Type*} [CommRing A] [CommRing A'] [Algebra ℤ A] (f : A →+* A')
    (z : (Σ k, ι k) → A) (g : MRing ι) : f (aeval z g) = aeval (fun p => f (z p)) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointSurjective».«ringHom_aeval» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_ringHom_aeval_a04587f19b09
