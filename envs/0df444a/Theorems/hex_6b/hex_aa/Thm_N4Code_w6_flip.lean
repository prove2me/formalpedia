-- Prove2me | Theorems.hex_6b.hex_aa.Thm_N4Code_w6_flip
-- name    : N4Code.w6_flip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:49.087877+00:00
-- url     : https://prove2.me/theorems/6baa29af-865b-56b9-8b06-ce3aec84c370
-- title:
--   N4 Code: w6 flip
-- statement:
--   Flipping the changed column does not change `w6`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L449-L458
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L449-L458

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.w6_flip {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col3) :
    w_i C 6 (flipBit t y) = w_i C 6 y := by sorry
