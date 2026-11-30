-- Prove2me | Theorems.hex_7e.hex_67.Thm_N4Code_totalCounts_eq_sum_indicator
-- name    : N4Code.totalCounts_eq_sum_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:11.114481+00:00
-- url     : https://prove2.me/theorems/7e672dc7-09ea-429f-8b5c-f5c36afb4f1c
-- title:
--   N4 Code: total Counts eq sum indicator
-- statement:
--   `totalCounts` is the number of columns whose type lies in the set.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2360-L2375
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2360-L2375

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_eq_sum_indicator {n : ℕ} (C : Code n) (S : Finset ℕ) :
    totalCounts C S = ∑ u : Fin n, if colVal (C u) ∈ S then 1 else 0 := by sorry
