-- Prove2me | Theorems.hex_60.hex_20.Thm_GlobalTheory_T_card_rank_completion_symmetry
-- name    : GlobalTheory.T.card_rank_completion_symmetry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:05:27.777033+00:00
-- url     : https://prove2.me/theorems/6020af5d-d8f2-5963-b7e4-5918b425ae92
-- title:
--   T: card rank completion symmetry
-- statement:
--   The T construction uses the card rank completion symmetry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardRankCompletionSymmetryStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardRankCompletionSymmetryStatement.lean#L7-L12

import Mathlib
import Definitions.hex_3b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankCompletionSymmetry
import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_80.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankCompletionSymmetryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_rank_completion_symmetry : ∀ (k : Type) [Field k] [Fintype k] (n ρ : ℕ), ρ ≤ n →
    Nat.card {D : Matrix (Fin n) (Fin n) k // D.rank = ρ} *
        ∏ j ∈ Finset.range (n - ρ), (Fintype.card k ^ n - Fintype.card k ^ j) =
      Nat.card {D : Matrix (Fin n) (Fin n) k // D.rank = n - ρ} *
        ∏ j ∈ Finset.range ρ, (Fintype.card k ^ n - Fintype.card k ^ j) := by sorry
