-- Prove2me | Theorems.hex_5f.hex_8e.Thm_N4Code_Y3_empty_of_w03_w13_odd
-- name    : N4Code.Y3_empty_of_w03_w13_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:35.735062+00:00
-- url     : https://prove2.me/theorems/5f8e0368-ef25-4814-b473-d3550679178e
-- title:
--   N4 Code: Y3 empty of w03 w13 odd
-- statement:
--   `thm:even` (Theorem 8) equality (i): w(c₁⊕c₃) and w(c₂⊕c₃) both odd ⇒ Y3 = ∅.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L416-L431
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L416-L431

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.Y3_empty_of_w03_w13_odd {n : ℕ} (C : Code n) (t : Fin n) (hcol : C t = col1)
    (hw0 : Odd (hammingDist (row0 C) (row2 C)))
    (hw1 : Odd (hammingDist (row1 C) (row2 C))) :
    ∀ y : Word n, ¬ Y3 C t y := by sorry
