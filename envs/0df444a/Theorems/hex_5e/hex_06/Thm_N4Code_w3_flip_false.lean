-- Prove2me | Theorems.hex_5e.hex_06.Thm_N4Code_w3_flip_false
-- name    : N4Code.w3_flip_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:30.598224+00:00
-- url     : https://prove2.me/theorems/5e06ef12-82ea-435c-8549-a1b88f517e6e
-- title:
--   N4 Code: w3 flip false
-- statement:
--   Flipping the changed (type-3) column with `y t = false` increases `w3` by one.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L420-L434
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L420-L434

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.w3_flip_false {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col3) (ht : y t = false) :
    w_i C 3 (flipBit t y) = w_i C 3 y + 1 := by sorry
