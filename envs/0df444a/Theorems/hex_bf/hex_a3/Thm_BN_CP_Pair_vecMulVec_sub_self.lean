-- Prove2me | Theorems.hex_bf.hex_a3.Thm_BN_CP_Pair_vecMulVec_sub_self
-- name    : BN.CP.Pair.vecMulVec_sub_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:09.282367+00:00
-- url     : https://prove2.me/theorems/bfa3c53a-8d62-559f-80e1-26bae34ae2e0
-- title:
--   Pair: vec Mul Vec sub self
-- statement:
--   The Pair construction uses the vec Mul Vec sub self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L79-L83
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L79-L83

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.vecMulVec_sub_self (x y : n → ℝ) :
    vecMulVec (x - y) (x - y) =
      vecMulVec x x - vecMulVec x y - vecMulVec y x + vecMulVec y y := by sorry

alias «BN».«vecMulVec_sub_self» := BN.CP.Pair.vecMulVec_sub_self
