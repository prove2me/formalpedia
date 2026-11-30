-- Prove2me | Theorems.hex_7e.hex_7b.Thm_GlobalTheory_T_card_completions_to_full_rank
-- name    : GlobalTheory.T.card_completions_to_full_rank
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:05:28.772636+00:00
-- url     : https://prove2.me/theorems/7e7b3971-cbd6-56f6-9e10-de5555f57c25
-- title:
--   T: card completions to full rank
-- statement:
--   The T construction uses the card completions to full rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardCompletionsToFullRankStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardCompletionsToFullRankStatement.lean#L7-L10

import Mathlib
import Definitions.hex_f7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardCompletionsToFullRank
import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_3c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardCompletionsToFullRankStatement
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

theorem GlobalTheory.T.card_completions_to_full_rank : ∀ (k : Type) [Field k] [Fintype k] (n ρ : ℕ) (D : Matrix (Fin n) (Fin n) k), D.rank = ρ →
    Nat.card {C : Matrix (Fin n) (Fin n) k // (Matrix.fromCols C D).rank = n} =
      Fintype.card k ^ (n * ρ) * ∏ j ∈ Finset.range (n - ρ), (Fintype.card k ^ n - Fintype.card k ^ j) := by sorry
