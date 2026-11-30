-- Prove2me | Theorems.hex_4e.hex_d7.Thm_N4Code_totalCounts_rowPermutedCode_rho13
-- name    : N4Code.totalCounts_rowPermutedCode_rho13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:16.005395+00:00
-- url     : https://prove2.me/theorems/4ed7e535-dafd-5ff2-a8d2-403fc17597ff
-- title:
--   N4 Code: total Counts row Permuted Code rho13
-- statement:
--   The N4 Code construction uses the total Counts row Permuted Code rho13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2601-L2608
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2601-L2608

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_rowPermutedCode_rho13 {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n) :
    totalCounts (rowPermutedCode rho13 C) {1,2,3,4,5,6} = n := by sorry
