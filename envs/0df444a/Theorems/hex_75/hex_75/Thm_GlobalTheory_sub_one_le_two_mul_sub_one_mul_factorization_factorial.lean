-- Prove2me | Theorems.hex_75.hex_75.Thm_GlobalTheory_sub_one_le_two_mul_sub_one_mul_factorization_factorial
-- name    : GlobalTheory.sub_one_le_two_mul_sub_one_mul_factorization_factorial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:08.867002+00:00
-- url     : https://prove2.me/theorems/757503ea-7c12-4e1e-aeb4-fe08a74cf4cd
-- title:
--   Global Theory: sub one le two mul sub one mul factorization factorial
-- statement:
--   The Global Theory construction uses the sub one le two mul sub one mul factorization factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSubOneLeThreeMulLogAddOne.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSubOneLeThreeMulLogAddOne.lean#L7-L32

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

theorem GlobalTheory.sub_one_le_two_mul_sub_one_mul_factorization_factorial {p B : ℕ} (hp : p.Prime)
    (hpB : p ≤ B) :
    (B : ℝ) - 1 ≤ 2 * (((p : ℝ) - 1) * ((B.factorial.factorization p : ℕ) : ℝ)) := by sorry
