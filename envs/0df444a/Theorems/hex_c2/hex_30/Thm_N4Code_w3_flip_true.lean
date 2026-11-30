-- Prove2me | Theorems.hex_c2.hex_30.Thm_N4Code_w3_flip_true
-- name    : N4Code.w3_flip_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:21.267312+00:00
-- url     : https://prove2.me/theorems/c23025db-6d1d-516d-ab11-c9cd65b26abf
-- title:
--   N4 Code: w3 flip true
-- statement:
--   Flipping the changed (type-3) column with `y t = true` decreases `w3` by one.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L400-L417
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L400-L417

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.w3_flip_true {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col3) (ht : y t = true) :
    w_i C 3 (flipBit t y) + 1 = w_i C 3 y := by sorry
