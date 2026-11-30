-- Prove2me | Theorems.hex_bf.hex_e8.Thm_GlobalTheory_BadShare_card_GG_eq
-- name    : GlobalTheory.BadShare.card_GG_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:40:56.853947+00:00
-- url     : https://prove2.me/theorems/bfe89d78-46e7-4cc0-8b8a-db364e8a9f06
-- title:
--   Bad Share: card GG eq
-- statement:
--   The Bad Share construction uses the card GG eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardGeneralLinearGroupPrimeField.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardGeneralLinearGroupPrimeField.lean#L19-L26

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardGeneralLinearGroupPrimeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare

theorem GlobalTheory.BadShare.card_GG_eq (g : ℕ) [Fact g.Prime] (N : ℕ) :
    Fintype.card (GG g N)
      = g ^ (N * (N - 1) / 2) * ∏ i ∈ Finset.range N, (g ^ (i + 1) - 1) := by sorry
