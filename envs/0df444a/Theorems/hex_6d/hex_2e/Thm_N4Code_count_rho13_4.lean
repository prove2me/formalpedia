-- Prove2me | Theorems.hex_6d.hex_2e.Thm_N4Code_count_rho13_4
-- name    : N4Code.count_rho13_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:07.329668+00:00
-- url     : https://prove2.me/theorems/6d2ee483-baca-4cab-8db1-401012deae1e
-- title:
--   N4 Code: count rho13 4
-- statement:
--   The N4 Code construction uses the count rho13 4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2568-L2574
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2568-L2574

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.count_rho13_4 {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n) :
    count (rowPermutedCode rho13 C) 4 = count C 1 := by sorry
