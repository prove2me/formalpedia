-- Prove2me | Theorems.hex_4e.hex_2c.Thm_N4Code_count_rho13_2
-- name    : N4Code.count_rho13_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:06.905208+00:00
-- url     : https://prove2.me/theorems/4e2c252a-d2eb-48df-be0c-19342f9bda5c
-- title:
--   N4 Code: count rho13 2
-- statement:
--   The N4 Code construction uses the count rho13 2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2559-L2565
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2559-L2565

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_rho13_2 {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n) :
    count (rowPermutedCode rho13 C) 2 = count C 2 := by sorry
