-- Prove2me | Theorems.hex_a8.hex_e0.Thm_N4Code_fiber_disjoint_1356
-- name    : N4Code.fiber_disjoint_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:28:50.877856+00:00
-- url     : https://prove2.me/theorems/a8e049de-4282-5886-ae62-6c579f454077
-- title:
--   N4 Code: fiber disjoint 1356
-- statement:
--   The type fibers of a `{1,3,5,6}` code are pairwise disjoint.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3789-L3795
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3789-L3795

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.fiber_disjoint_1356 {n : ℕ} (C : Code n) {i j : ℕ}
    (hij : i ≠ j) : Disjoint (fiber C i) (fiber C j) := by sorry
