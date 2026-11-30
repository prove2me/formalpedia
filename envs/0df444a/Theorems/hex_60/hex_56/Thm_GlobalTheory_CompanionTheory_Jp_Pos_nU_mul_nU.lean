-- Prove2me | Theorems.hex_60.hex_56.Thm_GlobalTheory_CompanionTheory_Jp_Pos_nU_mul_nU
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.nU_mul_nU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:54:19.568138+00:00
-- url     : https://prove2.me/theorems/6056c48a-1af9-586d-82c7-3299f626933c
-- title:
--   Pos: n U mul n U
-- statement:
--   The Pos construction uses the n U mul n U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L27-L29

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

theorem GlobalTheory.CompanionTheory.Jp.Pos.nU_mul_nU (Y' Y : Matrix (Fin n) (Fin n) k) : (nU Y' * nU Y : GL (Ix n) k) = nU (Y' + Y) := by sorry
