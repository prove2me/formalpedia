-- Prove2me | Theorems.hex_58.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_evalAtPrime_conj_777288b21ee6
-- name    : P2M_GroundTheory_Heights__Heights_evalAtPrime_conj_777288b21ee6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:37:04.974174+00:00
-- url     : https://prove2.me/theorems/585b930f-c7e1-58c4-acba-7bbf16d8ddc2
-- title:
--   P2 M Ground Theory Heights  Heights eval At Prime conj 777288b21ee6: P2 M Ground Theory Heights  Heights eval At Prime conj 777288b21ee6
-- statement:
--   The P2 M Ground Theory Heights  Heights eval At Prime conj 777288b21ee6 construction uses the P2 M Ground Theory Heights  Heights eval At Prime conj 777288b21ee6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean#L168-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean#L168-L172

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

theorem P2M_GroundTheory_Heights__Heights_evalAtPrime_conj_777288b21ee6 (h : IsOver ρ w x)
    (y : HomogeneousLocalization.AtPrime (ProjSpace.grading A N) x.asHomogeneousIdeal.toIdeal) :
    evalAtPrime h.conj y = starRingEnd ℂ (evalAtPrime h y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«evalAtPrime_conj» := P2M_GroundTheory_Heights__Heights_evalAtPrime_conj_777288b21ee6
