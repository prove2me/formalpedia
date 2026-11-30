-- Prove2me | Theorems.hex_81.hex_09.Thm_N4Code_dRow2_flip_col1
-- name    : N4Code.dRow2_flip_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:07.080592+00:00
-- url     : https://prove2.me/theorems/810948c2-3036-5e7e-9f86-23026378c38e
-- title:
--   N4 Code: d Row2 flip col1
-- statement:
--   Flipping bit t changes the row-2 distance by ±1 (changed column is type 1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L148-L152
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L148-L152

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dRow2_flip_col1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) :
    (y t = true → dRow C 2 (flipBit t y) = dRow C 2 y - 1) ∧
      (y t = false → dRow C 2 (flipBit t y) = dRow C 2 y + 1) := by sorry
