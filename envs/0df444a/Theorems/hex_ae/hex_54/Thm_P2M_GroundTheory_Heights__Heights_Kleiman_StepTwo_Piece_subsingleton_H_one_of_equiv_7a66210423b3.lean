-- Prove2me | Theorems.hex_ae.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_subsingleton_H_one_of_equiv_7a66210423b3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_subsingleton_H_one_of_equiv_7a66210423b3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:34:17.363662+00:00
-- url     : https://prove2.me/theorems/ae54cd63-ecf2-50cb-92c6-73d502dd4b0a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece subsingleton H one of equiv 7a66210423b3: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece subsingleton H one of equiv 7a66210423b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece subsingleton H one of equiv 7a66210423b3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece subsingleton H one of equiv 7a66210423b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L43-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L43-L63

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {n : ℕ} {U : Finset (Fin n)} {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_subsingleton_H_one_of_equiv_7a66210423b3 {G G' : Cell U → Type*} [∀ I, AddCommGroup (G I)]
    [∀ I, Module R (G I)] [∀ I, AddCommGroup (G' I)] [∀ I, Module R (G' I)]
    {ρ : ∀ I J : Cell U, I.1 ⊆ J.1 → G I →ₗ[R] G J} {ρ' : ∀ I J : Cell U, I.1 ⊆ J.1 → G' I →ₗ[R] G' J}
    (φ : ∀ I, G I ≃ₗ[R] G' I) (hφ : ∀ I J h m, φ J (ρ I J h m) = ρ' I J h (φ I m))
    (hG : Subsingleton (Cech.H G ρ 1)) : Subsingleton (Cech.H G' ρ' 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«subsingleton_H_one_of_equiv» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_subsingleton_H_one_of_equiv_7a66210423b3
