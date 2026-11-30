-- Prove2me | Theorems.hex_bb.hex_a5.Thm_N4Code_odd_of_even_add_odd
-- name    : N4Code.odd_of_even_add_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:41.417896+00:00
-- url     : https://prove2.me/theorems/bba54dd1-d9b2-5a17-83ea-fe91d15ddb9c
-- title:
--   N4 Code: odd of even add odd
-- statement:
--   b is odd when a+b is even and a is odd.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3023-L3026
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3023-L3026

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.odd_of_even_add_odd {a b : ℕ} (hab : Even (a + b)) (ha : Odd a) : Odd b := by sorry
