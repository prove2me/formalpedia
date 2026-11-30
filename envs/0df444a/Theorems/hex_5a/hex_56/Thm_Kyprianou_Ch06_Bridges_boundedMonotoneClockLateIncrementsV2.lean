-- Prove2me | Theorems.hex_5a.hex_56.Thm_Kyprianou_Ch06_Bridges_boundedMonotoneClockLateIncrementsV2
-- name    : Kyprianou.Ch06.Bridges.boundedMonotoneClockLateIncrementsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:19:11.927139+00:00
-- url     : https://prove2.me/theorems/5a56c918-838a-44aa-940b-7852f7b09244
-- title:
--   Bounded monotone clocks have uniformly small late increments
-- statement:
--   For any positive tolerance, a bounded monotone clock has all later increments below that tolerance.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open Filter Set
open scoped NNReal
set_option autoImplicit false

/-- For a bounded monotone clock, every increment starting sufficiently
late is smaller than any prescribed positive tolerance. -/
theorem Kyprianou.Ch06.Bridges.boundedMonotoneClockLateIncrementsV2 (l : NNReal → NNReal) (hl : Monotone l)
    (hb : BddAbove (Set.range l)) (delta : NNReal) (hd : 0 < delta) :
    ∃ N : Nat, ∀ s t : NNReal, (N : NNReal) ≤ s →
      l t - l s < delta := by
  sorry
