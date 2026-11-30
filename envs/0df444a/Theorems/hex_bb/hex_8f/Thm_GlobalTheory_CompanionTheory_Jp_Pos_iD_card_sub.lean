-- Prove2me | Theorems.hex_bb.hex_8f.Thm_GlobalTheory_CompanionTheory_Jp_Pos_iD_card_sub
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.iD_card_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:54:20.008458+00:00
-- url     : https://prove2.me/theorems/bb8f7115-557e-59d9-acb9-cf054d1e2d1c
-- title:
--   Pos: i D card sub
-- statement:
--   The Pos construction uses the i D card sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L163-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L163-L172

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

theorem GlobalTheory.CompanionTheory.Jp.Pos.iD_card_sub (g : GL (Ix n) k) :
    ∃ Y₀ : Matrix (Fin n) (Fin n) k, ∃ V W : Submodule k (Fin n → k), ∀ Y : Matrix (Fin n) (Fin n) k,
      Fintype.card k ^ iD (g * nU Y₀ * nU Y) = Nat.card (sV V W Y) := by sorry
