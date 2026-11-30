-- Prove2me | Theorems.hex_9d.hex_8c.Thm_N4Code_linear_w_i_eq_zero
-- name    : N4Code.linear_w_i_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:44.607942+00:00
-- url     : https://prove2.me/theorems/9d8c8ac2-1185-4418-a416-669b08826e38
-- title:
--   N4 Code: linear w i eq zero
-- statement:
--   Types other than 3, 5, 6 have weight zero in a linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L257-L268
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L257-L268

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_w_i_eq_zero {n3 n5 n6 : ℕ} {i : ℕ} (y : Word (n3 + n5 + n6))
    (hi3 : i ≠ 3) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    w_i (linearCode n3 n5 n6) i y = 0 := by sorry
