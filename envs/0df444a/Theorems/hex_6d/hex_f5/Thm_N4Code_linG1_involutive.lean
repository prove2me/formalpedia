-- Prove2me | Theorems.hex_6d.hex_f5.Thm_N4Code_linG1_involutive
-- name    : N4Code.linG1_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:05.605207+00:00
-- url     : https://prove2.me/theorems/6df54a5d-e9e4-4a5f-9e13-29c7ca32928e
-- title:
--   N4 Code: lin G1 involutive
-- statement:
--   `g1` is an involution.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4531-L4542
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4531-L4542

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linG1_involutive {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    linG1 C t (linG1 C t y) = y := by sorry
