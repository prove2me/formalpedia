-- Prove2me | Theorems.hex_aa.hex_eb.Thm_N4Code_w3_flip35
-- name    : N4Code.w3_flip35
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:41.167876+00:00
-- url     : https://prove2.me/theorems/aaeb2b40-1112-439c-afac-a70dbb99f7b0
-- title:
--   N4 Code: w3 flip35
-- statement:
--   Flipping the 3/5 bits complements the type-3 weight.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3544-L3605
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3544-L3605

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.w3_flip35 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    w_i (linearCode n3 n5 n6) 3 (flip35 y) = n3 - w_i (linearCode n3 n5 n6) 3 y := by sorry
