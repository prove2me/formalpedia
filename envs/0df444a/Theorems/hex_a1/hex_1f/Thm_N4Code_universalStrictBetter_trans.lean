-- Prove2me | Theorems.hex_a1.hex_1f.Thm_N4Code_universalStrictBetter_trans
-- name    : N4Code.universalStrictBetter_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:16.064861+00:00
-- url     : https://prove2.me/theorems/a11fde94-04b8-4a45-8527-eb14cb1304b7
-- title:
--   N4 Code: universal Strict Better trans
-- statement:
--   Strict universal domination is transitive.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7254-L7257
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7254-L7257

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalStrictBetter_trans {n : ℕ} {A B C : Code n} (hAB : UniversalStrictBetter A B)
    (hBC : UniversalStrictBetter B C) : UniversalStrictBetter A C := by sorry
