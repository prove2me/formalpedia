-- Prove2me | Theorems.hex_5f.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_mem_twist_e44e459fbc67
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_mem_twist_e44e459fbc67
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:34:12.026236+00:00
-- url     : https://prove2.me/theorems/5fa15ebb-72da-5566-989c-6769b78641da
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece zpow mul mem twist e44e459fbc67: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece zpow mul mem twist e44e459fbc67
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece zpow mul mem twist e44e459fbc67 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece zpow mul mem twist e44e459fbc67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L96-L98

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
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_mem_twist_e44e459fbc67 (Q : SubSystem S x Ω) (I : Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1) (k : ℤ)
    {q : Ω} (hq : q ∈ Q.sub I) : x i ^ k * q ∈ (Q.twist (twistSys S x k)).sub I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«zpow_mul_mem_twist» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_mem_twist_e44e459fbc67
