-- Prove2me | Theorems.hex_a8.hex_57.Thm_BN_CP_Pair_vecMulVec_add_self
-- name    : BN.CP.Pair.vecMulVec_add_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:32.187214+00:00
-- url     : https://prove2.me/theorems/a857c84e-515a-5ace-b2b5-ffc0491a8d76
-- title:
--   Pair: vec Mul Vec add self
-- statement:
--   The Pair construction uses the vec Mul Vec add self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L73-L77
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L73-L77

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.CP.Pair.vecMulVec_add_self (x y : n → ℝ) :
    vecMulVec (x + y) (x + y) =
      vecMulVec x x + vecMulVec x y + vecMulVec y x + vecMulVec y y := by sorry

alias «BN».«vecMulVec_add_self» := BN.CP.Pair.vecMulVec_add_self
