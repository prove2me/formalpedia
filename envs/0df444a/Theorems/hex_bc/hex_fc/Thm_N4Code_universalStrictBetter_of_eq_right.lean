-- Prove2me | Theorems.hex_bc.hex_fc.Thm_N4Code_universalStrictBetter_of_eq_right
-- name    : N4Code.universalStrictBetter_of_eq_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:26.66984+00:00
-- url     : https://prove2.me/theorems/bcfc251d-7f7c-42b6-b49a-713b6a2180fd
-- title:
--   N4 Code: universal Strict Better of eq right
-- statement:
--   A strict comparison is preserved when the left code is replaced by an
--   equal one.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5995-L6000
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5995-L6000

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalStrictBetter_of_eq_right {n : ℕ} {C D E : Code n} (hCD : UniversalEqual C D)
    (hDE : UniversalStrictBetter D E) : UniversalStrictBetter C E := by sorry
