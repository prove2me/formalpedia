-- Prove2me | Theorems.hex_72.hex_e0.Thm_BN_CP_Pair_IsCompletelyPositive_sum
-- name    : BN.CP.Pair.IsCompletelyPositive.sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:49.989607+00:00
-- url     : https://prove2.me/theorems/72e01e23-e375-4b9e-95f0-9752c36dc0d8
-- title:
--   Is Completely Positive: sum
-- statement:
--   The Is Completely Positive construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L122-L131
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L122-L131

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.IsCompletelyPositive.sum {q : ℕ} (C : Fin q → Matrix n n ℝ)
    (hC : ∀ a, IsCompletelyPositive (C a)) :
    IsCompletelyPositive (∑ a, C a) := by sorry

alias «BN».«IsCompletelyPositive».«sum» := BN.CP.Pair.IsCompletelyPositive.sum
