-- Prove2me | Theorems.hex_ba.hex_8c.Thm_N4Code_w6_flip35
-- name    : N4Code.w6_flip35
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:43.810792+00:00
-- url     : https://prove2.me/theorems/ba8c5f9f-9e73-5cd9-920b-e7150c9f82bc
-- title:
--   N4 Code: w6 flip35
-- statement:
--   Flipping the 3/5 bits leaves the type-6 weight unchanged.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3672-L3699
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3672-L3699

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.w6_flip35 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    w_i (linearCode n3 n5 n6) 6 (flip35 y) = w_i (linearCode n3 n5 n6) 6 y := by sorry
