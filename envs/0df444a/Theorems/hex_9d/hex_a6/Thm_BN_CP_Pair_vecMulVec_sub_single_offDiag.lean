-- Prove2me | Theorems.hex_9d.hex_a6.Thm_BN_CP_Pair_vecMulVec_sub_single_offDiag
-- name    : BN.CP.Pair.vecMulVec_sub_single_offDiag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:43.298137+00:00
-- url     : https://prove2.me/theorems/9da68629-4114-500f-9e7e-c1b70c6fc088
-- title:
--   Pair: vec Mul Vec sub single off Diag
-- statement:
--   The Pair construction uses the vec Mul Vec sub single off Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L243-L252
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L243-L252

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.vecMulVec_sub_single_offDiag {p q x y : n} (hpq : p ≠ q) (hxy : x ≠ y)
    (hpair : ({p, q} : Set n) ≠ {x, y}) :
    vecMulVec (e p - e q) (e p - e q) x y = 0 := by sorry

alias «BN».«vecMulVec_sub_single_offDiag» := BN.CP.Pair.vecMulVec_sub_single_offDiag
