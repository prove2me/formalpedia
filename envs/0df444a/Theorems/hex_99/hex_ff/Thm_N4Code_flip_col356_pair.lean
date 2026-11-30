-- Prove2me | Theorems.hex_99.hex_ff.Thm_N4Code_flip_col356_pair
-- name    : N4Code.flip_col356_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:55.005278+00:00
-- url     : https://prove2.me/theorems/99ff8aed-9875-544c-9a59-6c45b418bd74
-- title:
--   N4 Code: flip col356 pair
-- statement:
--   The flip of `col356 i` is a two-bit column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8333-L8344
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8333-L8344

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.flip_col356_pair (i : ℕ) (hi : i = 3 ∨ i = 5 ∨ i = 6) :
    ∃ a b : Fin 4, a ≠ b ∧ (flipCol (col356 i) = fun j : Fin 4 => j = a ∨ j = b) := by sorry
