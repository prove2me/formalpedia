-- Prove2me | Theorems.hex_82.hex_0d.Thm_N4Code_swapRows01Code_columns07
-- name    : N4Code.swapRows01Code_columns07
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:26.281959+00:00
-- url     : https://prove2.me/theorems/820d98c2-5683-4a7f-b27a-f3b8802f82dc
-- title:
--   N4 Code: swap Rows01 Code columns07
-- statement:
--   `swapRows01Code` preserves the Columns07 property.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1718-L1726
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1718-L1726

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.swapRows01Code_columns07 {n : ℕ} (C : Code n) (h07 : Columns07 C) :
    Columns07 (swapRows01Code C) := by sorry
