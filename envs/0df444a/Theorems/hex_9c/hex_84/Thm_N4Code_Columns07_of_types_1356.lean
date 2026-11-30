-- Prove2me | Theorems.hex_9c.hex_84.Thm_N4Code_Columns07_of_types_1356
-- name    : N4Code.Columns07_of_types_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:03.513701+00:00
-- url     : https://prove2.me/theorems/9c84e1f8-fd96-43c4-85df-c1180957f26d
-- title:
--   N4 Code: Columns07 of types 1356
-- statement:
--   A {1,3,5,6}-code is a Columns07 code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2846-L2859
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2846-L2859

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Columns07_of_types_1356 {n : ℕ} (C : Code n)
    (h : totalCounts C {1, 3, 5, 6} = n) : Columns07 C := by sorry
