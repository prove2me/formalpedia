-- Prove2me | Theorems.hex_77.hex_8f.Thm_GlobalTheory_T_card_fixed_lower_right_block
-- name    : GlobalTheory.T.card_fixed_lower_right_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:05:28.247968+00:00
-- url     : https://prove2.me/theorems/778fc7ae-54a2-47ed-bdeb-dca257ae20bb
-- title:
--   T: card fixed lower right block
-- statement:
--   The T construction uses the card fixed lower right block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardFixedLowerRightBlockStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardFixedLowerRightBlockStatement.lean#L7-L11

import Mathlib
import Definitions.hex_e6.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardFixedLowerRightBlock
import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardFixedLowerRightBlockStatement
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

theorem GlobalTheory.T.card_fixed_lower_right_block : ∀ (k : Type) [Field k] [Fintype k] (n : ℕ) (D : Matrix (Fin n) (Fin n) k),
    Nat.card {g : GL (Ix n) k // dBlk g = D} =
      Nat.card {g : GL (Ix n) k // lowerLeftBlock g = 0 ∧ dBlk g = 1} *
        Nat.card {C : Matrix (Fin n) (Fin n) k // (Matrix.fromCols C D).rank = n} := by sorry
