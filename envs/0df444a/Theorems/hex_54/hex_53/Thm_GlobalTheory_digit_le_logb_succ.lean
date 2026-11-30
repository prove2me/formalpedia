-- Prove2me | Theorems.hex_54.hex_53.Thm_GlobalTheory_digit_le_logb_succ
-- name    : GlobalTheory.digit_le_logb_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:32.933995+00:00
-- url     : https://prove2.me/theorems/545348af-c309-4ee6-bb6f-544eef8c4b50
-- title:
--   Global Theory: digit le logb succ
-- statement:
--   The Global Theory construction uses the digit le logb succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DigitsSumLeLogb.lean#L5-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DigitsSumLeLogb.lean#L5-L26

import Mathlib
import Definitions.hex_ae.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DigitsSumLeLogb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.digit_le_logb_succ (p d : ℕ) (hp : 1 < p) (hd : d < p) :
    (d : ℝ) ≤ ((p : ℝ) - 1) * Real.logb p ((d : ℝ) + 1) := by sorry
