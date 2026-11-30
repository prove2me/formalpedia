-- Prove2me | Theorems.hex_ac.hex_85.Thm_Kyprianou_Ch06_Bridges_noContactStrictBelowBaselineV2
-- name    : Kyprianou.Ch06.Bridges.noContactStrictBelowBaselineV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:33:14.940573+00:00
-- url     : https://prove2.me/theorems/ac8597cc-1dfe-5602-a180-5073a8c6f3cf
-- title:
--   A path without maximum contacts stays below its baseline
-- statement:
--   A compactly bounded right-continuous path with no new maximum contacts on (a,t] has its terminal value strictly below its maximum at a.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Order.Monotone
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- A right-continuous path without a maximum contact after a given baseline
time stays strictly below the running maximum at that baseline. -/
theorem Kyprianou.Ch06.Bridges.noContactStrictBelowBaselineV2 {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (a t : NNReal) (hat : a < t)
    (hRC : ∀ r, ContinuousWithinAt (fun u => X u w) (Ici r) r)
    (hb : ∀ r, BddAbove ((fun u : NNReal => X u w) '' Icc 0 r))
    (hNo : ∀ r, a < r → r ≤ t → X r w ≠ runningMaximum X r w) :
    X t w < runningMaximum X a w := by
  sorry
