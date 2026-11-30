-- Prove2me | Theorems.hex_4f.hex_bd.Thm_N4Code_universalEqual_symm
-- name    : N4Code.universalEqual_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:28.793453+00:00
-- url     : https://prove2.me/theorems/4fbd8fc2-bd77-56b1-a57d-a2655aae1d0b
-- title:
--   N4 Code: universal Equal symm
-- statement:
--   `UniversalEqual` is symmetric.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5983-L5985
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5983-L5985

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalEqual_symm {n : ℕ} {C D : Code n} (h : UniversalEqual C D) : UniversalEqual D C := by sorry
