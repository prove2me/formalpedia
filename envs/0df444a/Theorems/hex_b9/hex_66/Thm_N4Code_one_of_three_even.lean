-- Prove2me | Theorems.hex_b9.hex_66.Thm_N4Code_one_of_three_even
-- name    : N4Code.one_of_three_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:44.898438+00:00
-- url     : https://prove2.me/theorems/b966dbd3-f540-451e-ad23-8bbea3d702ff
-- title:
--   N4 Code: one of three even
-- statement:
--   One of three integers is even when their sum is even.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2344-L2356
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2344-L2356

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.one_of_three_even {a b c : ℕ} (h : Even (a + b + c)) :
    Even a ∨ Even b ∨ Even c := by sorry
