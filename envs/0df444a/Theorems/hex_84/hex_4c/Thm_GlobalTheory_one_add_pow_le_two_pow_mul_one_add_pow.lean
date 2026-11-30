-- Prove2me | Theorems.hex_84.hex_4c.Thm_GlobalTheory_one_add_pow_le_two_pow_mul_one_add_pow
-- name    : GlobalTheory.one_add_pow_le_two_pow_mul_one_add_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:33.24657+00:00
-- url     : https://prove2.me/theorems/844c5af4-922c-4e74-b045-eea1dd6142c4
-- title:
--   Global Theory: one add pow le two pow mul one add pow
-- statement:
--   The Global Theory construction uses the one add pow le two pow mul one add pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFourierSuperposition.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFourierSuperposition.lean#L6-L17

import Mathlib
import Definitions.hex_15.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSuperposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.one_add_pow_le_two_pow_mul_one_add_pow (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (1 + a) ^ n ≤ 2 ^ n * (1 + a ^ n) := by sorry
