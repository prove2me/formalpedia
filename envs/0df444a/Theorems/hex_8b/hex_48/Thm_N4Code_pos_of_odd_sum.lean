-- Prove2me | Theorems.hex_8b.hex_48.Thm_N4Code_pos_of_odd_sum
-- name    : N4Code.pos_of_odd_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:39.378157+00:00
-- url     : https://prove2.me/theorems/8b48aeec-e420-4418-9a14-19d1ab097f11
-- title:
--   N4 Code: pos of odd sum
-- statement:
--   An odd sum has a positive term.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3062-L3069
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3062-L3069

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.pos_of_odd_sum {a b : ℕ} (h : Odd (a + b)) : 0 < a ∨ 0 < b := by sorry
