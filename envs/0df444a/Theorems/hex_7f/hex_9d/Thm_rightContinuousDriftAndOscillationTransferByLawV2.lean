-- Prove2me | Theorems.hex_7f.hex_9d.Thm_rightContinuousDriftAndOscillationTransferByLawV2
-- name    : rightContinuousDriftAndOscillationTransferByLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:52:25.704326+00:00
-- url     : https://prove2.me/theorems/7f9de483-77b4-5606-a887-557a049295ce
-- title:
--   Equal laws of right-continuous processes preserve drift and oscillation at infinity
-- statement:
--   If two measurable real-valued processes have the same law and both have almost surely right-continuous paths, they agree on whether they drift asymptotically to either infinity or oscillate without bound.
-- source:
--   Kyprianou (2006), Chapter 7, transfer from countably many rational time evaluations

import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped NNReal Topology
set_option autoImplicit false

theorem rightContinuousDriftAndOscillationTransferByLawV2
    {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) (Q : Measure Xi) (X : NNReal → Omega → Real) (Y : NNReal → Xi → Real)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXrc : ∀ᵐ w ∂ P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hYrc : ∀ᵐ w ∂ Q, ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (hlaw : P.map (fun w t => X t w) = Q.map (fun w t => Y t w)) :
    (DriftsToNegInfinity P X ↔ DriftsToNegInfinity Q Y) ∧
    (DriftsToPosInfinity P X ↔ DriftsToPosInfinity Q Y) ∧
    (OscillatesAtInfinity P X ↔ OscillatesAtInfinity Q Y) := by
  sorry
