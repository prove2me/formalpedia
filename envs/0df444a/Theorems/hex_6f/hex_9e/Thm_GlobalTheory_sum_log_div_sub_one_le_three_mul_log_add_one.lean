-- Prove2me | Theorems.hex_6f.hex_9e.Thm_GlobalTheory_sum_log_div_sub_one_le_three_mul_log_add_one
-- name    : GlobalTheory.sum_log_div_sub_one_le_three_mul_log_add_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:43.653672+00:00
-- url     : https://prove2.me/theorems/6f9eca83-cc7a-4530-b977-90e50074c794
-- title:
--   Global Theory: sum log div sub one le three mul log add one
-- statement:
--   The Global Theory construction uses the sum log div sub one le three mul log add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSubOneLeThreeMulLogAddOne.lean#L90-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSubOneLeThreeMulLogAddOne.lean#L90-L111

import Mathlib
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.sum_log_div_sub_one_le_three_mul_log_add_one :
    ∀ (B : ℕ) (S : Finset ℕ), 3 ≤ B → (∀ p ∈ S, p.Prime) →
      (S.filter (fun p => B < p)).card ≤ B →
      ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) ≤ 3 * Real.log B + 1 := by sorry
