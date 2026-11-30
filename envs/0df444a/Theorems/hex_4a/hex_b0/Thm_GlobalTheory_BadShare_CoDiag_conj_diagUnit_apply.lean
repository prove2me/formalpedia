-- Prove2me | Theorems.hex_4a.hex_b0.Thm_GlobalTheory_BadShare_CoDiag_conj_diagUnit_apply
-- name    : GlobalTheory.BadShare.CoDiag.conj_diagUnit_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:35:14.726548+00:00
-- url     : https://prove2.me/theorems/4ab0e834-1f76-4dc7-a00d-8224050bcab4
-- title:
--   Co Diag: conj diag Unit apply
-- statement:
--   The Co Diag construction uses the conj diag Unit apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankLevelDatumIdempotentEqOfSameShape.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankLevelDatumIdempotentEqOfSameShape.lean#L58-L62

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.CoDiag
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.BadShare.CoDiag.conj_diagUnit_apply (t : Fin N → (ZMod g)ˣ) (u : GG g N) (a b : Fin N) :
    (diagUnit t * u * (diagUnit t)⁻¹).val a b = (t a : ZMod g) * u.val a b * ((t b)⁻¹ : (ZMod g)ˣ) := by sorry
