-- Prove2me | Theorems.hex_a0.hex_fb.Thm_GlobalTheory_T_card_rank_lower_left_eq_lower_right
-- name    : GlobalTheory.T.card_rank_lower_left_eq_lower_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:05:36.220117+00:00
-- url     : https://prove2.me/theorems/a0fbd598-bf60-557b-8718-0121baad506a
-- title:
--   T: card rank lower left eq lower right
-- statement:
--   The T construction uses the card rank lower left eq lower right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardRankLowerLeftEqLowerRightStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardRankLowerLeftEqLowerRightStatement.lean#L7-L9

import Mathlib
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankLowerLeftEqLowerRight
import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_75.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankLowerLeftEqLowerRightStatement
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

theorem GlobalTheory.T.card_rank_lower_left_eq_lower_right : ∀ (k : Type) [Field k] [Fintype k] (n i : ℕ),
    Nat.card {g : GL (Ix n) k // (lowerLeftBlock g).rank = i} = Nat.card {g : GL (Ix n) k // (dBlk g).rank = i} := by sorry
