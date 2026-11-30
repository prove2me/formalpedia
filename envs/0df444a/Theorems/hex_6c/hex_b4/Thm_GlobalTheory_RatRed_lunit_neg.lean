-- Prove2me | Theorems.hex_6c.hex_b4.Thm_GlobalTheory_RatRed_lunit_neg
-- name    : GlobalTheory.RatRed.lunit_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:37:49.725481+00:00
-- url     : https://prove2.me/theorems/6cb4b236-7698-5176-a086-b9c93f5197b1
-- title:
--   Rat Red: lunit neg
-- statement:
--   The Rat Red construction uses the lunit neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvolutionNormClassRemoveRationalFactor.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvolutionNormClassRemoveRationalFactor.lean#L24-L28

import Mathlib
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvolutionNormClassRemoveRationalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RatRed

theorem GlobalTheory.RatRed.lunit_neg {ℓ : ℕ} {r : ℚ} (hr : LUnit ℓ r) : LUnit ℓ (-r) := by sorry
