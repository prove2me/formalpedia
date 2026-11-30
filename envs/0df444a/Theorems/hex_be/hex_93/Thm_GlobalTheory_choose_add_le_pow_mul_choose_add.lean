-- Prove2me | Theorems.hex_be.hex_93.Thm_GlobalTheory_choose_add_le_pow_mul_choose_add
-- name    : GlobalTheory.choose_add_le_pow_mul_choose_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:19:36.951636+00:00
-- url     : https://prove2.me/theorems/be93cd97-a3c8-4f19-932f-421b55eb773b
-- title:
--   Global Theory: choose add le pow mul choose add
-- statement:
--   The Global Theory construction uses the choose add le pow mul choose add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChooseAddLePowMulChooseAdd.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChooseAddLePowMulChooseAdd.lean#L17-L40

import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChooseAddLePowMulChooseAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators Matrix
open Polynomial
open GlobalTheory

theorem GlobalTheory.choose_add_le_pow_mul_choose_add (a b : ℕ) (y : ℝ) (hy : 0 ≤ y)
    (h : (a : ℝ) ≤ b + y * (b + 1)) (n : ℕ) :
    (((a + n).choose n : ℕ) : ℝ) ≤ (1 + y) ^ n * (((b + n).choose n : ℕ) : ℝ) := by sorry
