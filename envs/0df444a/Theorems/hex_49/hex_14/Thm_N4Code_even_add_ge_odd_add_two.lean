-- Prove2me | Theorems.hex_49.hex_14.Thm_N4Code_even_add_ge_odd_add_two
-- name    : N4Code.even_add_ge_odd_add_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:25.31291+00:00
-- url     : https://prove2.me/theorems/4914057d-72e9-4be7-b0e7-8e8729bf8935
-- title:
--   N4 Code: even add ge odd add two
-- statement:
--   If `a` and `b` are even and `a + b ≥ 2q + 1`, then `a + b ≥ 2q + 2`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2069-L2081
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2069-L2081

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.even_add_ge_odd_add_two {a b q : ℕ} (hparA : Even a) (hparB : Even b)
    (hge : a + b ≥ 2 * q + 1) :
    a + b ≥ 2 * q + 2 := by sorry
