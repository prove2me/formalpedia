-- Prove2me | Theorems.hex_cb.hex_ca.Thm_N4Code_totalCounts_16_of_columns07
-- name    : N4Code.totalCounts_16_of_columns07
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:13.921931+00:00
-- url     : https://prove2.me/theorems/cbca9097-dd44-49b1-a391-6a0b8afa3ae5
-- title:
--   N4 Code: total Counts 16 of columns07
-- statement:
--   The N4 Code construction uses the total Counts 16 of columns07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3616-L3621
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3616-L3621

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_16_of_columns07 {n : ℕ} (C : Code n) (h07 : Columns07 C)
    (h0 : count C 0 = 0) (h7 : count C 7 = 0) : totalCounts C {1,2,3,4,5,6} = n := by sorry
