-- Prove2me | Theorems.hex_a3.hex_2e.Thm_BN_CP_Pair_isCompletelyPositive_vecMulVec_add_smul_sub_single
-- name    : BN.CP.Pair.isCompletelyPositive_vecMulVec_add_smul_sub_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:22.420714+00:00
-- url     : https://prove2.me/theorems/a32eb67e-2925-5263-9a8d-f00f2586326c
-- title:
--   Pair: is Completely Positive vec Mul Vec add smul sub single
-- statement:
--   **CP09.** A rank-one pair update with `0 ≤ h ≤ pᵢ pⱼ` stays completely positive.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L190-L220
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L190-L220

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.isCompletelyPositive_vecMulVec_add_smul_sub_single {p : n → ℝ} (hp : 0 ≤ p)
    {i j : n} (hij : i ≠ j) {h : ℝ} (h0 : 0 ≤ h) (hle : h ≤ p i * p j) :
    IsCompletelyPositive
      (vecMulVec p p + h • vecMulVec (e i - e j) (e i - e j)) := by sorry

alias «BN».«isCompletelyPositive_vecMulVec_add_smul_sub_single» := BN.CP.Pair.isCompletelyPositive_vecMulVec_add_smul_sub_single
