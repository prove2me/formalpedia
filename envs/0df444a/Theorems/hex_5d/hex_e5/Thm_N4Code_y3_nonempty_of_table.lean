-- Prove2me | Theorems.hex_5d.hex_e5.Thm_N4Code_y3_nonempty_of_table
-- name    : N4Code.y3_nonempty_of_table
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:53.0888+00:00
-- url     : https://prove2.me/theorems/5de5db9a-c881-55ab-b6c7-217d5727a66c
-- title:
--   N4 Code: y3 nonempty of table
-- statement:
--   The N4 Code construction uses the y3 nonempty of table property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1056-L1101
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1056-L1101

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.y3_nonempty_of_table {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : C t = col1) (h07 : Columns07 C)
    (a1 a2 a3 a4 a5 a6 a7 : ℕ)
    (ha1 : 1 ≤ a1)
    (hb1 : a1 ≤ count C 1) (hb2 : a2 ≤ count C 2) (hb3 : a3 ≤ count C 3)
    (hb4 : a4 ≤ count C 4) (hb5 : a5 ≤ count C 5) (hb6 : a6 ≤ count C 6)
    (hb7 : a7 ≤ count C 7)
    (hEq : 2 * (a2 + a3 + a6 + a7) = count C 2 + count C 3 + count C 6 + count C 7)
    (hLe2 : 2 * (a4 + a5 + a6 + a7) ≤ count C 4 + count C 5 + count C 6 + count C 7)
    (hLe4 : 2 * (a1 + a3 + a5 + a7) ≤ count C 1 + count C 3 + count C 5 + count C 7) :
    ∃ y : Word n, Y3 C t y := by sorry
