-- Prove2me | Theorems.hex_97.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_locLen_quot_eq_zero_ffcba1ffecf8
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_locLen_quot_eq_zero_ffcba1ffecf8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:36:19.809463+00:00
-- url     : https://prove2.me/theorems/97aa1e9a-64dc-51e1-91ce-75439c7cc63b
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective loc Len quot eq zero ffcba1ffecf8: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective loc Len quot
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective loc Len quot eq zero ffcba1ffecf8 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective loc Len quot eq zero ffcba1ffecf8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L177-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L177-L193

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_locLen_quot_eq_zero_ffcba1ffecf8 {R : Type*} [CommRing R] (m : Ideal R) [m.IsPrime] {a : R} (ha : a ∉ m) :
    locLen m (R ⧸ Ideal.span {a}) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointSurjective».«locLen_quot_eq_zero» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_locLen_quot_eq_zero_ffcba1ffecf8
