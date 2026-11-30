-- Prove2me | Theorems.hex_8d.hex_ed.Thm_N4Code_Y5_implies_htrue
-- name    : N4Code.Y5_implies_htrue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:09.793797+00:00
-- url     : https://prove2.me/theorems/8ded4810-5f75-5e1b-8f87-783686f115f8
-- title:
--   N4 Code: Y5 implies htrue
-- statement:
--   y ∈ Y5 forces y_t = true for a type-1 changed column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L211-L222
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L211-L222

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y5_implies_htrue {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col1)
    (hy : Y5 C t y) : y t = true := by sorry
