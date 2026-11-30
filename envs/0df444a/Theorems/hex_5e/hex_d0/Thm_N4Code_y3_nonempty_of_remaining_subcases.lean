-- Prove2me | Theorems.hex_5e.hex_d0.Thm_N4Code_y3_nonempty_of_remaining_subcases
-- name    : N4Code.y3_nonempty_of_remaining_subcases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:18.226295+00:00
-- url     : https://prove2.me/theorems/5ed03cba-33a0-5798-9591-abbfb31489fb
-- title:
--   N4 Code: y3 nonempty of remaining subcases
-- statement:
--   The N4 Code construction uses the y3 nonempty of remaining subcases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1303-L1371
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1303-L1371

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.y3_nonempty_of_remaining_subcases {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : C t = col1) (h07 : Columns07 C)
    (h2e : Even (count C 2)) (h3o : Odd (count C 3))
    (h6o : Odd (count C 6)) (h7e : Even (count C 7))
    (hsub : (0 < count C 2) ∨ (0 < count C 7) ∨
      (0 < count C 4 + count C 5) ∨ (3 ≤ count C 1)) :
    ∃ y : Word n, Y3 C t y := by sorry
