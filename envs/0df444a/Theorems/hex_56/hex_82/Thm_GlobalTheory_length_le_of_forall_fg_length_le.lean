-- Prove2me | Theorems.hex_56.hex_82.Thm_GlobalTheory_length_le_of_forall_fg_length_le
-- name    : GlobalTheory.length_le_of_forall_fg_length_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:32:52.365902+00:00
-- url     : https://prove2.me/theorems/5682cb39-33a8-5ba0-b356-b5a45deab0d5
-- title:
--   Global Theory: length le of forall fg length le
-- statement:
--   The Global Theory construction uses the length le of forall fg length le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthLeOfForallFgSubmoduleLengthLe.lean#L6-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthLeOfForallFgSubmoduleLengthLe.lean#L6-L30

import Mathlib
import Definitions.hex_a8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthLeOfForallFgSubmoduleLengthLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
open GlobalTheory

theorem GlobalTheory.length_le_of_forall_fg_length_le (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (b : ℕ∞)
    (h : ∀ N : Submodule O M, N.FG → Module.length O N ≤ b) : Module.length O M ≤ b := by sorry
