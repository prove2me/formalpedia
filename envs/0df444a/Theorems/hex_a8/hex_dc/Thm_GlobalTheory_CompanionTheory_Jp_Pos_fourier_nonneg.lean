-- Prove2me | Theorems.hex_a8.hex_dc.Thm_GlobalTheory_CompanionTheory_Jp_Pos_fourier_nonneg
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.fourier_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:53:09.995033+00:00
-- url     : https://prove2.me/theorems/a8dc28ac-3d3a-5aee-8c52-cd8dd21a4fd6
-- title:
--   Pos: fourier nonneg
-- statement:
--   The Pos construction uses the fourier nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L229-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L229-L275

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

theorem GlobalTheory.CompanionTheory.Jp.Pos.fourier_nonneg (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (V W : Submodule k (Fin n → k)) (a : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧
      (∑ Y : Matrix (Fin n) (Fin n) k, (starRingEnd ℂ) (ψ₀ (Matrix.trace (Y * β))) * (Nat.card (sV V W Y) : ℂ) ^ a) = x ∧
      ((∃ c : Fin a → Fin n → k, (∀ i, c i ∈ V) ∧
        ∀ Y : Matrix (Fin n) (Fin n) k, (∀ i, c i ᵥ* Y ∈ W) → Matrix.trace (Y * β) = 0) → 0 < x) := by sorry
