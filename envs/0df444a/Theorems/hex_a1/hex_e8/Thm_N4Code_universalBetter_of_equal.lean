-- Prove2me | Theorems.hex_a1.hex_e8.Thm_N4Code_universalBetter_of_equal
-- name    : N4Code.universalBetter_of_equal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:33.644657+00:00
-- url     : https://prove2.me/theorems/a1e867a1-d2cd-5b67-bafe-2a0e787315b2
-- title:
--   N4 Code: universal Better of equal
-- statement:
--   Equality of performance implies weak domination.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7274-L7277
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7274-L7277

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalBetter_of_equal {n : ℕ} {C D : Code n} (h : UniversalEqual C D) :
    UniversalBetter C D := by sorry
