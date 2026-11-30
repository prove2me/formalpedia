-- Prove2me | Theorems.hex_60.hex_a7.Thm_N4Code_flipCol_injective
-- name    : N4Code.flipCol_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:01.838818+00:00
-- url     : https://prove2.me/theorems/60a7cbcf-ae53-47dd-ab6c-b191059d3b53
-- title:
--   N4 Code: flip Col injective
-- statement:
--   `flipCol` is injective.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8404-L8407
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8404-L8407

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.flipCol_injective : Function.Injective flipCol := by sorry
