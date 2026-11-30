-- Prove2me | Theorems.hex_62.hex_fe.Thm_N4Code_universalBetter_of_strict
-- name    : N4Code.universalBetter_of_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:30.156135+00:00
-- url     : https://prove2.me/theorems/62fe3807-4310-54ce-8c6a-6f1dd7b1642e
-- title:
--   N4 Code: universal Better of strict
-- statement:
--   Strict universal domination implies weak.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7268-L7271
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7268-L7271

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalBetter_of_strict {n : ℕ} {C D : Code n} (h : UniversalStrictBetter C D) :
    UniversalBetter C D := by sorry
