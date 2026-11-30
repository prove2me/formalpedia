-- Prove2me | Theorems.hex_95.hex_08.Thm_N4Code_linY13_complement_closed
-- name    : N4Code.linY13_complement_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:06.015898+00:00
-- url     : https://prove2.me/theorems/9508c8d5-510d-53d9-81c3-8cb3994e9fda
-- title:
--   N4 Code: lin Y13 complement closed
-- statement:
--   Flipping at t maps the complement of Y1 ∪ Y3 into itself.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4524-L4528
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4524-L4528

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linY13_complement_closed {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY1 C t y ∨ linY3 C t y) →
      ¬ (linY1 C t (flipBit t y) ∨ linY3 C t (flipBit t y)) := by sorry
