-- Prove2me | Theorems.hex_54.hex_32.Thm_N4Code_lin_y_mem
-- name    : N4Code.lin_y_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:25.514485+00:00
-- url     : https://prove2.me/theorems/5432cfee-b5e7-599c-949f-f58d88b00822
-- title:
--   N4 Code: lin y mem
-- statement:
--   Exhaustiveness of the linear-case zones.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L832-L836
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L832-L836

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_y_mem {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    linY1 C t y ∨ linY2 C t y ∨ linY3 C t y ∨ linY4 C t y ∨ linY5 C t y := by sorry
