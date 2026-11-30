-- Prove2me | Theorems.hex_54.hex_57.Thm_GlobalTheory_CompanionTheory_Jp_Pos_iD_card_wM
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.iD_card_wM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:54:19.523148+00:00
-- url     : https://prove2.me/theorems/54579910-d692-5d50-8cad-4dc51495ed39
-- title:
--   Pos: i D card w M
-- statement:
--   The Pos construction uses the i D card w M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L174-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L174-L190

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.Pos.iD_card_wM (Y : Matrix (Fin n) (Fin n) k) :
    Fintype.card k ^ iD ((wM : GL (Ix n) k) * nU Y) = Nat.card (sV (⊤ : Submodule k (Fin n → k)) ⊥ Y) := by sorry
