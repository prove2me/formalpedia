-- Prove2me | Theorems.hex_75.hex_da.Thm_N4Code_cast_half_sub
-- name    : N4Code.cast_half_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:41.924479+00:00
-- url     : https://prove2.me/theorems/75da6366-5cfd-45ff-9c93-c1ec0a1a7ad7
-- title:
--   N4 Code: cast half sub
-- statement:
--   The even-difference cast: (n1 - n2)/2 in ℚ is ((n1 : ℚ) - n2)/2.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5052-L5075
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5052-L5075

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

theorem N4Code.cast_half_sub (n1 n2 : ℕ) (hge : n2 ≤ n1) (hpar : Even n1 ↔ Even n2) :
    (((n1 - n2) / 2 : ℕ) : ℚ) = ((n1 : ℚ) - n2) / 2 := by sorry
