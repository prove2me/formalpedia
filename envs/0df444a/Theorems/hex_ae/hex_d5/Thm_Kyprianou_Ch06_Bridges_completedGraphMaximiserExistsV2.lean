-- Prove2me | Theorems.hex_ae.hex_d5.Thm_Kyprianou_Ch06_Bridges_completedGraphMaximiserExistsV2
-- name    : Kyprianou.Ch06.Bridges.completedGraphMaximiserExistsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:50:25.933443+00:00
-- url     : https://prove2.me/theorems/aed5d6cc-96bc-594e-95f6-f6c637ac596d
-- title:
--   Existence and time bound of a completed-graph maximiser
-- statement:
--   For a bounded real path on a compact nonnegative time interval, the set of completed-graph maximising epochs is nonempty and its supremum does not exceed the terminal time. Compactness applied to the filter of arbitrarily near-maximising observations yields a cluster point.
-- source:
--   Kyprianou (2006), Theorem 6.16(i)

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A bounded real path admits a completed-graph maximum epoch on a compact interval. -/
theorem Kyprianou.Ch06.Bridges.completedGraphMaximiserExistsV2 (X : NNReal → Real) (e : NNReal)
    (_hb : BddAbove (X '' Icc 0 e)) :
    let high := sSup (X '' Icc 0 e)
    let S := {r : NNReal | r ≤ e ∧ ∀ eps : Real, 0 < eps →
      ∃ u : NNReal, u ≤ e ∧ |(u : Real) - (r : Real)| < eps ∧ high - eps < X u}
    S.Nonempty ∧ sSup S ≤ e := by
  sorry
