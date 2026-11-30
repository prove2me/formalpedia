-- Prove2me | Theorems.hex_68.hex_b9.Thm_GlobalTheory_CompanionTheory_Jp_Pos_card_pow_sV
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.card_pow_sV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:51.250136+00:00
-- url     : https://prove2.me/theorems/68b9966a-12c3-5901-8f80-bc107c94d0f0
-- title:
--   Pos: card pow s V
-- statement:
--   The Pos construction uses the card pow s V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L219-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L219-L227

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

theorem GlobalTheory.CompanionTheory.Jp.Pos.card_pow_sV (V W : Submodule k (Fin n → k)) (a : ℕ) (Y : Matrix (Fin n) (Fin n) k)
    [∀ (c : Fin a → Fin n → k), Decidable (∀ i, c i ∈ V ∧ c i ᵥ* Y ∈ W)] :
    (Nat.card (sV V W Y) : ℂ) ^ a =
      ∑ c : Fin a → Fin n → k, if ∀ i, c i ∈ V ∧ c i ᵥ* Y ∈ W then 1 else 0 := by sorry
