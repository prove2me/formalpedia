-- Prove2me | Theorems.hex_81.hex_b7.Thm_GlobalTheory_CompanionTheory_Jp_Pos_split_exists
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.split_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:54:03.903139+00:00
-- url     : https://prove2.me/theorems/81b734a5-c866-5e13-b263-7bb7ef1ddab9
-- title:
--   Pos: split exists
-- statement:
--   The Pos construction uses the split exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L126-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L126-L161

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

theorem GlobalTheory.CompanionTheory.Jp.Pos.split_exists (C D : Matrix (Fin n) (Fin n) k) :
    ∃ Y₀ : Matrix (Fin n) (Fin n) k, ∀ x₁ x₂ : Fin n → k, ∃ x : Fin n → k,
      x ᵥ* C = x₁ ᵥ* C ∧ x ᵥ* (D + C * Y₀) = x₂ ᵥ* (D + C * Y₀) := by sorry
