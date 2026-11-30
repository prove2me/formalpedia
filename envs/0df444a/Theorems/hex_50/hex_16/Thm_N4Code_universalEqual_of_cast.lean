-- Prove2me | Theorems.hex_50.hex_16.Thm_N4Code_universalEqual_of_cast
-- name    : N4Code.universalEqual_of_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:47.649994+00:00
-- url     : https://prove2.me/theorems/50160862-793a-468c-a2da-cede9b13d174
-- title:
--   N4 Code: universal Equal of cast
-- statement:
--   Transporting an equality comparison along an equal-length cast.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6499-L6503
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6499-L6503

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalEqual_of_cast {m n : ℕ} (h : m = n) {C D : Code m} (hCD : UniversalEqual C D) :
    UniversalEqual (cast (congrArg Code h) C) (cast (congrArg Code h) D) := by sorry
