-- Prove2me | Theorems.hex_7a.hex_a9.Thm_BN_CP_Pair_eq_of_lt_pair
-- name    : BN.CP.Pair.eq_of_lt_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:41.946671+00:00
-- url     : https://prove2.me/theorems/7aa90436-0221-5a23-8c4e-9e5313b416ce
-- title:
--   Pair: eq of lt pair
-- statement:
--   The Pair construction uses the eq of lt pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L268-L272
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Pair.lean#L268-L272

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
variable [LinearOrder n]

theorem BN.CP.Pair.eq_of_lt_pair {a b c d : n} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Set n) = {c, d}) : a = c ∧ b = d := by sorry

alias «BN».«eq_of_lt_pair» := BN.CP.Pair.eq_of_lt_pair
