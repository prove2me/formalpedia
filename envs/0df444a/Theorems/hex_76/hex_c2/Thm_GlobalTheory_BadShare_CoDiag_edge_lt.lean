-- Prove2me | Theorems.hex_76.hex_c2.Thm_GlobalTheory_BadShare_CoDiag_edge_lt
-- name    : GlobalTheory.BadShare.CoDiag.edge_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:36:34.733176+00:00
-- url     : https://prove2.me/theorems/76c2a6cb-8894-4c57-9e60-39dcb7621930
-- title:
--   Co Diag: edge lt
-- statement:
--   The Co Diag construction uses the edge lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankLevelDatumIdempotentEqOfSameShape.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankLevelDatumIdempotentEqOfSameShape.lean#L75-L78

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

theorem GlobalTheory.BadShare.CoDiag.edge_lt (L : Lev g N) (a b : Fin N) (h : L.Edge a b) : a < b := by sorry
