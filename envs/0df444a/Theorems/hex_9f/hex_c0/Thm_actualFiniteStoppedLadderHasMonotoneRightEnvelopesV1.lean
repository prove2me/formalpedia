-- Prove2me | Theorems.hex_9f.hex_c0.Thm_actualFiniteStoppedLadderHasMonotoneRightEnvelopesV1
-- name    : actualFiniteStoppedLadderHasMonotoneRightEnvelopesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:06:08.902273+00:00
-- url     : https://prove2.me/theorems/9fc0710c-9bc2-556d-ae5f-c22aa3ce9094
-- title:
--   The finite actual stopped ladder coordinates have exact monotone right envelopes
-- statement:
--   For a nondecreasing right-continuous running maximum the actual stopped inverse time and height coordinates are nondecreasing and agree with the order infima over strictly later labels.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem actualFiniteStoppedLadderHasMonotoneRightEnvelopesV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hM : Monotone (fun t => runningMaximum X t w))
    (hRight : ∀ t : NNReal, ContinuousWithinAt (fun u => runningMaximum X u w) (Ici t) t) :
    let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let p (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D then
        (inverseLocalTime L s w,
         (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal) else (⊤,⊤)
    Monotone (fun s => (p s).1) ∧ Monotone (fun s => (p s).2) ∧
      (∀ s, (p s).1 = ⨅ r : NNReal, if s < r then (p r).1 else ⊤) ∧
      (∀ s, (p s).2 = ⨅ r : NNReal, if s < r then (p r).2 else ⊤) := by sorry
