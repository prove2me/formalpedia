-- Prove2me | Theorems.hex_91.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_one_mem_idealMod_15ce2ff38f0a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_one_mem_idealMod_15ce2ff38f0a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:34:15.969777+00:00
-- url     : https://prove2.me/theorems/91f6bd75-7a9b-5868-97e0-8c964fabb40f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece one mem ideal Mod 15ce2ff38f0a: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece one mem ideal Mod 15ce2ff38f0a
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece one mem ideal Mod 15ce2ff38f0a construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece one mem ideal Mod 15ce2ff38f0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L112-L115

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_one_mem_idealMod_15ce2ff38f0a {pp : Ideal (Poly S N)} (I : Chart x) {j : Fin (N + 1)} (hj : j ∈ I.1)
    (hX : (X j : Poly S N) ∈ pp) : (1 : Ω) ∈ idealMod (x := x) pp I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«one_mem_idealMod» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_one_mem_idealMod_15ce2ff38f0a
