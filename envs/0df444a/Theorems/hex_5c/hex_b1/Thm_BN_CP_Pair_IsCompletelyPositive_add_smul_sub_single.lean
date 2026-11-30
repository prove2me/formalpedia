-- Prove2me | Theorems.hex_5c.hex_b1.Thm_BN_CP_Pair_IsCompletelyPositive_add_smul_sub_single
-- name    : BN.CP.Pair.IsCompletelyPositive.add_smul_sub_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:34.254648+00:00
-- url     : https://prove2.me/theorems/5cb1ba9f-13a7-503e-97d7-fea020f22608
-- title:
--   Is Completely Positive: add smul sub single
-- statement:
--   **CP10.** Lemma `lem:pair`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L223-L241
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L223-L241

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.IsCompletelyPositive.add_smul_sub_single {C : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) {i j : n} (hij : i ≠ j) {h : ℝ}
    (h0 : 0 ≤ h) (hle : h ≤ C i j) :
    IsCompletelyPositive (C + h • vecMulVec (e i - e j) (e i - e j)) := by sorry

alias «BN».«IsCompletelyPositive».«add_smul_sub_single» := BN.CP.Pair.IsCompletelyPositive.add_smul_sub_single
