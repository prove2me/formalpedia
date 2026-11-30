-- Prove2me | Theorems.hex_bc.hex_4b.Thm_GlobalTheory_Shin_IsoPart_character_conjRep
-- name    : GlobalTheory.Shin.IsoPart.character_conjRep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:04:08.53651+00:00
-- url     : https://prove2.me/theorems/bc4b1df6-a3eb-44c2-a6e5-01a3aeb713f3
-- title:
--   Iso Part: character conj Rep
-- statement:
--   The Iso Part construction uses the character conj Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean#L37-L43

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin
open Polynomial GlobalTheory.CuspGL
open scoped Classical
open GlobalTheory.Shin.IsoPart

theorem GlobalTheory.Shin.IsoPart.character_conjRep {G : Type} [Group G] {n : ℕ} (σ : Representation ℂ G (Fin n → ℂ)) (g : G) :
    (conjRep σ).character g = star (σ.character g) := by sorry
