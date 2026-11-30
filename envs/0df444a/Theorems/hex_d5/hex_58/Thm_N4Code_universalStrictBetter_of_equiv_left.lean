-- Prove2me | Theorems.hex_d5.hex_58.Thm_N4Code_universalStrictBetter_of_equiv_left
-- name    : N4Code.universalStrictBetter_of_equiv_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:59.911677+00:00
-- url     : https://prove2.me/theorems/d558d03d-fd53-49de-a5c7-9ff0b3b615a4
-- title:
--   N4 Code: universal Strict Better of equiv left
-- statement:
--   Strict universal domination transfers along an equivalence of the first
--   code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5975-L5980
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5975-L5980

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalStrictBetter_of_equiv_left {n : ℕ} {C D R : Code n} (hRD : Equivalent R D)
    (h : UniversalStrictBetter R C) : UniversalStrictBetter D C := by sorry
