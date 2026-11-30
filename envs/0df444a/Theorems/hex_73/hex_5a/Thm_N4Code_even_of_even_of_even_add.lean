-- Prove2me | Theorems.hex_73.hex_5a.Thm_N4Code_even_of_even_of_even_add
-- name    : N4Code.even_of_even_of_even_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:37.581527+00:00
-- url     : https://prove2.me/theorems/735a311a-3ee9-56ef-8dd3-37ceba386d0f
-- title:
--   N4 Code: even of even of even add
-- statement:
--   b is even when a and a+b are even.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3017-L3020
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3017-L3020

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.even_of_even_of_even_add {a b : ℕ} (hab : Even (a + b)) (ha : Even a) : Even b := by sorry
