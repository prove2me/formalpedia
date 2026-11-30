-- Prove2me | Theorems.hex_78.hex_ec.Thm_N4Code_dOp_eq_min_col1
-- name    : N4Code.dOp_eq_min_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:37.618129+00:00
-- url     : https://prove2.me/theorems/78ec5d41-3954-4e9b-b7f4-9539e29f5f73
-- title:
--   N4 Code: d Op eq min col1
-- statement:
--   d_O(F_t y) = min(d₁−1, d₂−1, d₄+1) for a type-1 changed column with
--   y_t = 1: the y_1 = 1 branch of paper Example 7 (s=1→s'=3), eq. (85)
--   (formula for d'_O); workhorse for the Class-I Y3/Y5 characterizations
--   (eqs. (271)-(274)).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L198-L208
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L198-L208

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dOp_eq_min_col1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col1)
    (hyt : y t = true) :
    dOp C t y = min (dRow C 0 y - 1) (min (dRow C 1 y - 1) (dRow C 3 y + 1)) := by sorry
