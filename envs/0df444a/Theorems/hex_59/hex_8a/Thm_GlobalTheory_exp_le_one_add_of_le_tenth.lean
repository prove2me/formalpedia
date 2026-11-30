-- Prove2me | Theorems.hex_59.hex_8a.Thm_GlobalTheory_exp_le_one_add_of_le_tenth
-- name    : GlobalTheory.exp_le_one_add_of_le_tenth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:42.161107+00:00
-- url     : https://prove2.me/theorems/598ae698-4a81-48e3-a024-d2c686ef891e
-- title:
--   Global Theory: exp le one add of le tenth
-- statement:
--   The Global Theory construction uses the exp le one add of le tenth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChooseAddLePowMulChooseAdd.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChooseAddLePowMulChooseAdd.lean#L42-L52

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

theorem GlobalTheory.exp_le_one_add_of_le_tenth (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 10) :
    Real.exp x ≤ 1 + 53 / 50 * x := by sorry
