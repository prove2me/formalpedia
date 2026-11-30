-- Prove2me | Theorems.hex_78.hex_4b.Thm_N4Code_totalCounts_replace_eq
-- name    : N4Code.totalCounts_replace_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:28.248803+00:00
-- url     : https://prove2.me/theorems/784b81e8-d1c1-4393-8624-8f4500ddb82e
-- title:
--   N4 Code: total Counts replace eq
-- statement:
--   Replacing a column by another whose type is in the same type set preserves
--   `totalCounts` over that set.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2379-L2388
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2379-L2388

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.totalCounts_replace_eq {n : ℕ} (C : Code n) (t : Fin n) (s' : Column) (S : Finset ℕ)
    (ha : colVal (C t) ∈ S) (hb : colVal s' ∈ S) :
    totalCounts (replaceColumn C t s') S = totalCounts C S := by sorry
