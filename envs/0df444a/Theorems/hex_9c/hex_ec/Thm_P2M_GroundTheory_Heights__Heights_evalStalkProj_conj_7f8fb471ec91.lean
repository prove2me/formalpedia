-- Prove2me | Theorems.hex_9c.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_evalStalkProj_conj_7f8fb471ec91
-- name    : P2M_GroundTheory_Heights__Heights_evalStalkProj_conj_7f8fb471ec91
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:07.280848+00:00
-- url     : https://prove2.me/theorems/9ceca457-dadc-5666-b810-2967e7d28f8d
-- title:
--   P2 M Ground Theory Heights  Heights eval Stalk Proj conj 7f8fb471ec91: P2 M Ground Theory Heights  Heights eval Stalk Proj conj 7f8fb471ec91
-- statement:
--   The P2 M Ground Theory Heights  Heights eval Stalk Proj conj 7f8fb471ec91 construction uses the P2 M Ground Theory Heights  Heights eval Stalk Proj conj 7f8fb471ec91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean#L179-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean#L179-L181

import Mathlib
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {A : Type u} [CommRing A] {N : ℕ}
variable {ρ : A →+* ℂ} {w : Fin (N + 1) → ℂ} {x : ProjectiveSpectrum (ProjSpace.grading A N)}

theorem P2M_GroundTheory_Heights__Heights_evalStalkProj_conj_7f8fb471ec91 (h : IsOver ρ w x) (y : (projectiveSpace A N).presheaf.stalk x) :
    evalStalkProj h.conj y = starRingEnd ℂ (evalStalkProj h y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«evalStalkProj_conj» := P2M_GroundTheory_Heights__Heights_evalStalkProj_conj_7f8fb471ec91
