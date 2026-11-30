-- Prove2me | Theorems.hex_c6.hex_02.Thm_Kyprianou_Ch06_WorkerC_maximumContactClosureDifferenceCountable
-- name    : Kyprianou.Ch06.WorkerC.maximumContactClosureDifferenceCountable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:07:25.703372+00:00
-- url     : https://prove2.me/theorems/c6029347-b006-41f2-8784-650b44b9256b
-- title:
--   Closing the maximum contact set adds at most countably many points
-- statement:
--   For a right-continuous real path bounded above on compact intervals, the closure of its running-maximum contact set differs from the contact set by at most countably many points.
-- source:
--   Kyprianou Chapter 6, occupation at the running maximum

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Closing the maximum-contact set adds at most countably many points,
since every noncontact point has a right-hand contact-free interval. -/

theorem Kyprianou.Ch06.WorkerC.maximumContactClosureDifferenceCountable {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (hX : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t)) :
    (closure (MaximumContactTimes X w) \ MaximumContactTimes X w).Countable := by
  sorry
