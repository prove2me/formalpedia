-- Prove2me | Theorems.hex_ce.hex_79.Thm_N4Code_hcol_mem_3456_of_16
-- name    : N4Code.hcol_mem_3456_of_16
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:19.641538+00:00
-- url     : https://prove2.me/theorems/ce79ff22-eb75-507f-beac-47ee0e1cb803
-- title:
--   N4 Code: hcol mem 3456 of 16
-- statement:
--   With |1|=|2|=0, every column of a 1..6-code has type in {3,4,5,6}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2645-L2656
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2645-L2656

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hcol_mem_3456_of_16 {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (hc1 : count C 1 = 0) (hc2 : count C 2 = 0) (t : Fin n) :
    colVal (C t) ∈ ({3,4,5,6} : Finset ℕ) := by sorry
