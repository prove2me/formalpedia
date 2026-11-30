-- Prove2me | Theorems.hex_77.hex_d0.Thm_GlobalTheory_CompanionTheory_Jp_Pos_card_lker
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.card_lker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:54:17.939813+00:00
-- url     : https://prove2.me/theorems/77d006e3-6ed2-5374-85b9-a600c61bb715
-- title:
--   Pos: card lker
-- statement:
--   The Pos construction uses the card lker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L80-L90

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

theorem GlobalTheory.CompanionTheory.Jp.Pos.card_lker (M : Matrix (Fin n) (Fin n) k) :
    Fintype.card k ^ (n - M.rank) = Nat.card {x : Fin n → k // x ᵥ* M = 0} := by sorry
