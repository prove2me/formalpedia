-- Prove2me | Theorems.hex_8c.hex_d7.Thm_GlobalTheory_PrimeRecipSum_sum_inv_pred_small
-- name    : GlobalTheory.PrimeRecipSum.sum_inv_pred_small
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:26.908668+00:00
-- url     : https://prove2.me/theorems/8cd722ba-21c2-4bd1-bebd-bca8aa6a226d
-- title:
--   Prime Recip Sum: sum inv pred small
-- statement:
--   The Prime Recip Sum construction uses the sum inv pred small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPrimesInvPredLeLoglog.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPrimesInvPredLeLoglog.lean#L7-L21

import Mathlib
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPrimeLogDivPredLeLogAdd
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPrimesInvPredLeLoglog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimeRecipSum
open Finset

theorem GlobalTheory.PrimeRecipSum.sum_inv_pred_small (y : ℕ) (hy : y ≤ 8) :
    ∑ p ∈ (range (y + 1)).filter Nat.Prime, 1 / ((p : ℝ) - 1) ≤ 23 / 12 := by sorry
