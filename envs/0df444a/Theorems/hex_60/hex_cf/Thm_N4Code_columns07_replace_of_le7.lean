-- Prove2me | Theorems.hex_60.hex_cf.Thm_N4Code_columns07_replace_of_le7
-- name    : N4Code.columns07_replace_of_le7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:57.754714+00:00
-- url     : https://prove2.me/theorems/60cf2741-da8e-47bb-95cc-d74eecca4b28
-- title:
--   N4 Code: columns07 replace of le7
-- statement:
--   Replacing a column of a Columns07 code by a column of type ≤ 7 keeps the
--   Columns07 property.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3473-L3483
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3473-L3483

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.columns07_replace_of_le7 {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n)
    (s' : Column) (hs' : colVal s' ≤ 7) : Columns07 (replaceColumn C t s') := by sorry
