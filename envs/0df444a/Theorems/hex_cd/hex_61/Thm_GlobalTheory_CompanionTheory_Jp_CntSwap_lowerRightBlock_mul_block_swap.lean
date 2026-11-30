-- Prove2me | Theorems.hex_cd.hex_61.Thm_GlobalTheory_CompanionTheory_Jp_CntSwap_lowerRightBlock_mul_block_swap
-- name    : GlobalTheory.CompanionTheory.Jp.CntSwap.lowerRightBlock_mul_block_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:53:11.281192+00:00
-- url     : https://prove2.me/theorems/cd61a52e-fc99-5c4b-ba51-c8f7865907b6
-- title:
--   Cnt Swap: lower Right Block mul block swap
-- statement:
--   The Cnt Swap construction uses the lower Right Block mul block swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardRankLowerLeftEqLowerRight.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardRankLowerLeftEqLowerRight.lean#L13-L18

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankLowerLeftEqLowerRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.CntSwap

theorem GlobalTheory.CompanionTheory.Jp.CntSwap.lowerRightBlock_mul_block_swap {k : Type} [Field k] {n : ℕ} (g : GL (Ix n) k) :
    dBlk (g * swapW k n) = lowerLeftBlock g := by sorry
