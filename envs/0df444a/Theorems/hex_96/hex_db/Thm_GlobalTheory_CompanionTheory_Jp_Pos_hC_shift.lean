-- Prove2me | Theorems.hex_96.hex_db.Thm_GlobalTheory_CompanionTheory_Jp_Pos_hC_shift
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.hC_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:53:12.702645+00:00
-- url     : https://prove2.me/theorems/96db7673-466f-5db1-a8d5-ba5101fe1a4c
-- title:
--   Pos: h C shift
-- statement:
--   The Pos construction uses the h C shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L67-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L67-L78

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

theorem GlobalTheory.CompanionTheory.Jp.Pos.hC_shift (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (a : ℕ) (g : GL (Ix n) k)
    (Y' : Matrix (Fin n) (Fin n) k) :
    hC ψ₀ β a (g * nU Y') = ψ₀ (Matrix.trace (Y' * β)) * hC ψ₀ β a g := by sorry
