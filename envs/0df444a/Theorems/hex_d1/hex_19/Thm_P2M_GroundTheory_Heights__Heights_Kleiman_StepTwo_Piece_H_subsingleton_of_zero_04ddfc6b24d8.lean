-- Prove2me | Theorems.hex_d1.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_H_subsingleton_of_zero_04ddfc6b24d8
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_H_subsingleton_of_zero_04ddfc6b24d8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:35:05.309957+00:00
-- url     : https://prove2.me/theorems/d119b1a8-c002-54e2-b0e2-cd21ae994f80
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece H subsingleton of zero 04ddfc6b24d8: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece H subsingleton of zero 04ddfc6b24d8
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece H subsingleton of zero 04ddfc6b24d8 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece H subsingleton of zero 04ddfc6b24d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L32-L41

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_H_subsingleton_of_zero_04ddfc6b24d8 {G : Cell U → Type*} [∀ I, AddCommGroup (G I)] [∀ I, Module R (G I)]
    (ρ : ∀ I J : Cell U, I.1 ⊆ J.1 → G I →ₗ[R] G J) (h : ∀ I, Subsingleton (G I)) (i : ℕ) :
    Subsingleton (Cech.H G ρ i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«H_subsingleton_of_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_H_subsingleton_of_zero_04ddfc6b24d8
