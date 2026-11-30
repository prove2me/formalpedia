-- Prove2me | Theorems.hex_ad.hex_4c.Thm_N4Code_w5_eq_w5Arg_of_Y5WeightCond
-- name    : N4Code.w5_eq_w5Arg_of_Y5WeightCond
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:58:08.591147+00:00
-- url     : https://prove2.me/theorems/ad4c60b3-1696-4963-81d2-33fba35d25a8
-- title:
--   N4 Code: w5 eq w5 Arg of Y5 Weight Cond
-- statement:
--   The Y5 weight equation determines `w5` as `w5Arg C w6`, using the parity of
--   `|5|` and `|6|` to make the half-difference exact.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1262-L1286
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1262-L1286

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.w5_eq_w5Arg_of_Y5WeightCond {n : ℕ} (C : Code n) (w3 w5 w6 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6)) (h : Y5WeightCond C w3 w5 w6) :
    w5 = w5Arg C w6 := by sorry
