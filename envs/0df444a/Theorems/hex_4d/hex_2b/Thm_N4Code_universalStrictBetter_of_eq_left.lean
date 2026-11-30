-- Prove2me | Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left
-- name    : N4Code.universalStrictBetter_of_eq_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:02.721219+00:00
-- url     : https://prove2.me/theorems/4d2b35a9-84fe-41fc-9a3a-22998688c57c
-- title:
--   N4 Code: universal Strict Better of eq left
-- statement:
--   A strict comparison is preserved when the right code is replaced by an
--   equal one.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6004-L6009
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6004-L6009

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalStrictBetter_of_eq_left {n : ℕ} {C D E : Code n} (hDE : UniversalStrictBetter D E)
    (hEC : UniversalEqual E C) : UniversalStrictBetter D C := by sorry
