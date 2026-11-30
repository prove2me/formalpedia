-- Prove2me | Theorems.hex_97.hex_a1.Thm_N4Code_two_mul_lt_of_odd
-- name    : N4Code.two_mul_lt_of_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:51.240841+00:00
-- url     : https://prove2.me/theorems/97a10b94-6e27-5d04-a6cc-6d6eb673e8c3
-- title:
--   N4 Code: two mul lt of odd
-- statement:
--   If `b` is odd and `2a ≤ b`, then `2a < b` (the gap is the missing even).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4142-L4153
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4142-L4153

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.two_mul_lt_of_odd {a b : ℕ} (hodd : Odd b) (hle : 2 * a ≤ b) : 2 * a < b := by sorry
