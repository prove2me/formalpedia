-- Prove2me | Theorems.hex_4a.hex_9b.Thm_N4Code_cast_code_apply
-- name    : N4Code.cast_code_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:22.705713+00:00
-- url     : https://prove2.me/theorems/4a9bfba6-f30c-5a95-b72f-b87da37a73da
-- title:
--   N4 Code: cast code apply
-- statement:
--   Applying a cast of a `Code` to an index first transports the index.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5823-L5826
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5823-L5826

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.cast_code_apply {m n : ℕ} (h : m = n) (f : Code m) (x : Fin n) :
    (cast (congrArg Code h) f) x = f (Fin.cast h.symm x) := by sorry
