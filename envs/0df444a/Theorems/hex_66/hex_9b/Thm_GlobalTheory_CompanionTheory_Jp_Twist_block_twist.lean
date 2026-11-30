-- Prove2me | Theorems.hex_66.hex_9b.Thm_GlobalTheory_CompanionTheory_Jp_Twist_block_twist
-- name    : GlobalTheory.CompanionTheory.Jp.Twist.block_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:51:27.073167+00:00
-- url     : https://prove2.me/theorems/669b2509-a71a-5c95-91dc-3da5b218f5cd
-- title:
--   Twist: block twist
-- statement:
--   The Twist construction uses the block twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSquareCongruenceConjugation.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSquareCongruenceConjugation.lean#L7-L16

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_ea.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSquareCongruenceConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Twist

theorem GlobalTheory.CompanionTheory.Jp.Twist.block_twist {O L : Type} [CommRing O] [Field L] [Algebra O L] {n : ℕ} (ϖ : O) (w : L)
    (hw : w = algebraMap O L ϖ) (A B C D : Matrix (Fin n) (Fin n) O) :
    (fromBlocks A B (ϖ • C) D).map (algebraMap O L) *
        fromBlocks (1 : Matrix (Fin n) (Fin n) L) 0 0 (w • 1) =
      fromBlocks (1 : Matrix (Fin n) (Fin n) L) 0 0 (w • 1) *
        (fromBlocks A (ϖ • B) C D).map (algebraMap O L) := by sorry
