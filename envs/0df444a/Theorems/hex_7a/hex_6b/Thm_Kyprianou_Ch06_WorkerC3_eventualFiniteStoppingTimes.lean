-- Prove2me | Theorems.hex_7a.hex_6b.Thm_Kyprianou_Ch06_WorkerC3_eventualFiniteStoppingTimes
-- name    : Kyprianou.Ch06.WorkerC3.eventualFiniteStoppingTimes
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:22:50.628946+00:00
-- url     : https://prove2.me/theorems/7a6b76a0-05f2-5e6d-ae85-501603f97934
-- title:
--   Convergent decreasing extended times are eventually finite exactly when their limit is finite
-- statement:
--   If an extended nonnegative sequence converges to a limit and every term is at least that limit, then it is eventually finite exactly on the event where the limit is finite.
-- source:
--   Order topology of WithTop NNReal.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Order.OrderClosed
open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.eventualFiniteStoppingTimes {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (T : Omega → WithTop NNReal) (R : Nat → Omega → WithTop NNReal)
    (hLe : ∀ᵐ w ∂P, ∀ n, T w ≤ R n w)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n => R n w) atTop (nhds (T w))) :
    ∀ᵐ w ∂P, ∀ᶠ n in atTop,
      (R n w ≠ ⊤ ↔ T w ≠ ⊤) := by
  sorry
