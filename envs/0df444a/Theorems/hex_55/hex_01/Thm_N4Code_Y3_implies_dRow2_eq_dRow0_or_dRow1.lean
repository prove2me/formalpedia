-- Prove2me | Theorems.hex_55.hex_01.Thm_N4Code_Y3_implies_dRow2_eq_dRow0_or_dRow1
-- name    : N4Code.Y3_implies_dRow2_eq_dRow0_or_dRow1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:10.534123+00:00
-- url     : https://prove2.me/theorems/55010151-3672-4031-9fa5-b03c2ab48464
-- title:
--   N4 Code: Y3 implies d Row2 eq d Row0 or d Row1
-- statement:
--   y ∈ Y3 forces d₂(y) = d₁(y) or d₂(y) = d₂(y) (row 2 equals row 0 or row 1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L364-L402
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L364-L402

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y3_implies_dRow2_eq_dRow0_or_dRow1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (hy : Y3 C t y) :
    dRow C 2 y = dRow C 0 y ∨ dRow C 2 y = dRow C 1 y := by sorry
