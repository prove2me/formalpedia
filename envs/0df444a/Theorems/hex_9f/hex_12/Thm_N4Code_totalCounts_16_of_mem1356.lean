-- Prove2me | Theorems.hex_9f.hex_12.Thm_N4Code_totalCounts_16_of_mem1356
-- name    : N4Code.totalCounts_16_of_mem1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:15.338665+00:00
-- url     : https://prove2.me/theorems/9f12306f-b68a-4443-9e32-bdf7d91749e9
-- title:
--   N4 Code: total Counts 16 of mem1356
-- statement:
--   The N4 Code construction uses the total Counts 16 of mem1356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3666-L3678
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3666-L3678

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_16_of_mem1356 {n : ℕ} (C : Code n)
    (h : ∀ t : Fin n, colVal (C t) ∈ ({1,3,5,6} : Finset ℕ)) :
    totalCounts C {1,2,3,4,5,6} = n := by sorry
