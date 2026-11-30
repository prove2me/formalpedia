-- Prove2me | Theorems.hex_7a.hex_7f.Thm_N4Code_linY13_closed
-- name    : N4Code.linY13_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:04.098462+00:00
-- url     : https://prove2.me/theorems/7a7f7d2f-3b17-57ee-b6fb-902a2cb65c38
-- title:
--   N4 Code: lin Y13 closed
-- statement:
--   Flipping at t maps Y1 ∪ Y3 back to itself.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4515-L4521
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4515-L4521

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY13_closed {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    (linY1 C t (flipBit t y) ∨ linY3 C t (flipBit t y)) →
      (linY1 C t y ∨ linY3 C t y) := by sorry
