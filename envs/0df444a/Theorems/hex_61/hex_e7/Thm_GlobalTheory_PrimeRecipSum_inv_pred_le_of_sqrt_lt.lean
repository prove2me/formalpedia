-- Prove2me | Theorems.hex_61.hex_e7.Thm_GlobalTheory_PrimeRecipSum_inv_pred_le_of_sqrt_lt
-- name    : GlobalTheory.PrimeRecipSum.inv_pred_le_of_sqrt_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:22.599053+00:00
-- url     : https://prove2.me/theorems/61e71997-763b-4168-ac53-f48cfab19c9b
-- title:
--   Prime Recip Sum: inv pred le of sqrt lt
-- statement:
--   The Prime Recip Sum construction uses the inv pred le of sqrt lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPrimesInvPredLeLoglog.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPrimesInvPredLeLoglog.lean#L23-L39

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

theorem GlobalTheory.PrimeRecipSum.inv_pred_le_of_sqrt_lt (y s p : ℕ) (hy : 2 ≤ y) (hs : y < (s + 1) * (s + 1))
    (hp : Nat.Prime p) (hps : s < p) :
    1 / ((p : ℝ) - 1) ≤ 2 / Real.log y * (Real.log p / ((p : ℝ) - 1)) := by sorry
