-- Prove2me | Theorems.hex_db.hex_5d.Thm_N4Code_col356_pair
-- name    : N4Code.col356_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:49.89091+00:00
-- url     : https://prove2.me/theorems/db5d27b9-f682-4e9b-be7f-bd739b0ea3fb
-- title:
--   N4 Code: col356 pair
-- statement:
--   `col356 i` is a two-bit column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8319-L8330
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8319-L8330

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.col356_pair (i : ℕ) (hi : i = 3 ∨ i = 5 ∨ i = 6) :
    ∃ a b : Fin 4, a ≠ b ∧ (col356 i = fun j : Fin 4 => j = a ∨ j = b) := by sorry
