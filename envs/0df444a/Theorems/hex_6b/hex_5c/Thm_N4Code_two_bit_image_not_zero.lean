-- Prove2me | Theorems.hex_6b.hex_5c.Thm_N4Code_two_bit_image_not_zero
-- name    : N4Code.two_bit_image_not_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:06.374817+00:00
-- url     : https://prove2.me/theorems/6b5c0b53-10d0-5545-bf58-97a7b2d7a041
-- title:
--   N4 Code: two bit image not zero
-- statement:
--   The image of a two-bit column under a row permutation and a flip still
--   has exactly two ones, so it is never type 0.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8356-L8380
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8356-L8380

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.two_bit_image_not_zero (ρ : Equiv (Fin 4) (Fin 4)) (b : Bool) (i : ℕ)
    (hi : i = 3 ∨ i = 5 ∨ i = 6) : actType ρ b i ≠ 0 := by sorry
