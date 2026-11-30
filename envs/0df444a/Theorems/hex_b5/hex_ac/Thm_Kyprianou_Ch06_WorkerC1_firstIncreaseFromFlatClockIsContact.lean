-- Prove2me | Theorems.hex_b5.hex_ac.Thm_Kyprianou_Ch06_WorkerC1_firstIncreaseFromFlatClockIsContact
-- name    : Kyprianou.Ch06.WorkerC1.firstIncreaseFromFlatClockIsContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:09:24.067218+00:00
-- url     : https://prove2.me/theorems/b5ac7b49-2c04-5ee5-987d-bd7d09d3ff53
-- title:
--   First increase of a contact-supported clock is a maximum contact
-- statement:
--   If an increasing clock is constant on every interval without maximum contacts, a finite strict inverse at level zero where the clock still equals zero is a maximum-contact time.
-- source:
--   Kyprianou (2006), Theorem 6.7, continuous local time construction.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.firstIncreaseFromFlatClockIsContact
    {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hX : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hm : Monotone (fun t => L t w))
    (hflat : ∀ a b : NNReal, a ≤ b →
      (MaximumContactTimes X w ∩ Ioc a b = ∅) → L a w = L b w)
    (u : NNReal) (hu : inverseLocalTime L 0 w = (u : WithTop NNReal))
    (hLu : L u w = 0) :
    X u w = runningMaximum X u w := by
  sorry
