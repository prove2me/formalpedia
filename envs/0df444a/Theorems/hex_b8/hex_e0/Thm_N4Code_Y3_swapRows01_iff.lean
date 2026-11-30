-- Prove2me | Theorems.hex_b8.hex_e0.Thm_N4Code_Y3_swapRows01_iff
-- name    : N4Code.Y3_swapRows01_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:26.439704+00:00
-- url     : https://prove2.me/theorems/b8e08ea8-f774-47b6-ae74-0c2da161ad66
-- title:
--   N4 Code: Y3 swap Rows01 iff
-- statement:
--   Y₃ is invariant under the swap-and-flip equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1861-L1865
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1861-L1865

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y3_swapRows01_iff {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n) (hcol : C t = col1) (y : Word n) :
    Y3 C t y ↔ Y3 (swapRows01Code C) t (wordFlip01 C y) := by sorry
