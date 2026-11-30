-- Prove2me | Theorems.hex_99.hex_55.Thm_GlobalTheory_T_card_levelDatum_group_mul_pow
-- name    : GlobalTheory.T.card_levelDatum_group_mul_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:24:57.779659+00:00
-- url     : https://prove2.me/theorems/99556d50-277e-4399-aed3-d2470f6571fe
-- title:
--   T: card level Datum group mul pow
-- statement:
--   The T construction uses the card level Datum group mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardLevelDatumGroupMulPowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardLevelDatumGroupMulPowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLevelDatumGroupMulPow
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_ab.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLevelDatumGroupMulPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_levelDatum_group_mul_pow : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ L : Lev g N, Nat.card {u // L.Mem u} * g ^ (if L.sharp = true then L.k else 0) = g ^ (N * (N - 1) / 2) := by sorry
