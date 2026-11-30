-- Prove2me | Theorems.hex_74.hex_3e.Thm_N4Code_types_1356_of_totalCounts
-- name    : N4Code.types_1356_of_totalCounts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:38.586651+00:00
-- url     : https://prove2.me/theorems/743eac7c-aaf1-498e-a45f-3aae6b67e9d8
-- title:
--   N4 Code: types 1356 of total Counts
-- statement:
--   All columns of a {1,3,5,6}-code are in the set {1,3,5,6}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L471-L481
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L471-L481

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.types_1356_of_totalCounts {n : ℕ} (C : Code n)
    (h : totalCounts C {1, 3, 5, 6} = n) (t : Fin n) :
    colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 := by sorry
