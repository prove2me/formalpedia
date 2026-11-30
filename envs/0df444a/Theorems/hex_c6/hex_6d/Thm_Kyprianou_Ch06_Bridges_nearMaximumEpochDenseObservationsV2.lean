-- Prove2me | Theorems.hex_c6.hex_6d.Thm_Kyprianou_Ch06_Bridges_nearMaximumEpochDenseObservationsV2
-- name    : Kyprianou.Ch06.Bridges.nearMaximumEpochDenseObservationsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:20:49.120254+00:00
-- url     : https://prove2.me/theorems/c66d11b6-2f58-5334-b8cd-1bbfc2ebf15a
-- title:
--   Near-maximum epoch from dense observations and endpoint
-- statement:
--   Right continuity implies that the supremum of times strictly above a level equals the supremum over a countable dense time sequence together with the actual right endpoint.
-- source:
--   Kyprianou (2006), Theorem 6.16(i)

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- The last physical time above a strict level is obtained from dense
observations and the actual right endpoint. Right continuity is sufficient. -/
theorem Kyprianou.Ch06.Bridges.nearMaximumEpochDenseObservationsV2 (X : NNReal → Real) (e : NNReal) (a : Real)
    (q : Nat → NNReal) (hq : Dense (range q))
    (hRC : ∀ t, ContinuousWithinAt X (Ici t) t)
    (hne : ∃ u : NNReal, u ≤ e ∧ a < X u) :
    sSup {v : Real | ∃ u : NNReal, (u : Real) = v ∧ u ≤ e ∧ a < X u} =
      max (if a < X e then (e : Real) else 0)
        (⨆ k : Nat, if q k ≤ e ∧ a < X (q k) then (q k : Real) else 0) := by
  sorry
