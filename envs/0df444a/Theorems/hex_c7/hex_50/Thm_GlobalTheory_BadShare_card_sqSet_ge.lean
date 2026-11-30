-- Prove2me | Theorems.hex_c7.hex_50.Thm_GlobalTheory_BadShare_card_sqSet_ge
-- name    : GlobalTheory.BadShare.card_sqSet_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T01:59:41.102311+00:00
-- url     : https://prove2.me/theorems/c750a641-c38d-49fa-ace3-1de28f4153d9
-- title:
--   Bad Share: card sq Set ge
-- statement:
--   The Bad Share construction uses the card sq Set ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardMonicSquarefreeUnitConstPolysGe.lean#L137-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardMonicSquarefreeUnitConstPolysGe.lean#L137-L153

import Mathlib
import Definitions.hex_d2.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SamePartIffOfNeZero
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardMonicSquarefreeUnitConstPolysGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory.BadShare.SqCount

theorem GlobalTheory.BadShare.card_sqSet_ge : ∀ (g : ℕ) [Fact g.Prime], ∀ N : ℕ, 1 ≤ N →
    (g : ℝ) ^ N - 2 * (g : ℝ) ^ (N - 1) ≤ ((sqSet g N).card : ℝ) := by sorry
