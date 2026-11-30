-- Prove2me | Theorems.hex_99.hex_48.Thm_GlobalTheory_CompanionTheory_Jp_Pos_count_sV
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.count_sV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:12.881914+00:00
-- url     : https://prove2.me/theorems/9948a16b-a2d2-57f7-a9b9-d7095ca67d7c
-- title:
--   Pos: count s V
-- statement:
--   The Pos construction uses the count s V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L92-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L92-L124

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

theorem GlobalTheory.CompanionTheory.Jp.Pos.count_sV (C D : Matrix (Fin n) (Fin n) k)
    (h : ∀ x : Fin n → k, x ᵥ* C = 0 → x ᵥ* D = 0 → x = 0)
    (hs : ∀ x₁ x₂ : Fin n → k, ∃ x : Fin n → k, x ᵥ* C = x₁ ᵥ* C ∧ x ᵥ* D = x₂ ᵥ* D)
    (Y : Matrix (Fin n) (Fin n) k) :
    Fintype.card k ^ (n - (D + C * Y).rank) =
      Nat.card (sV (LinearMap.range C.vecMulLinear) (LinearMap.range D.vecMulLinear) Y) := by sorry
