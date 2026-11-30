-- Prove2me | Theorems.hex_c8.hex_77.Thm_Kyprianou_Ch06_WorkerC3_occupationIncrementAtContact
-- name    : Kyprianou.Ch06.WorkerC3.occupationIncrementAtContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:22:40.340906+00:00
-- url     : https://prove2.me/theorems/c877ddb3-d72d-5d7e-9ebc-a9345d029ff2
-- title:
--   Chronological occupation increments restart at maximum contacts
-- statement:
--   If a nondecreasing clock equals cumulative physical occupation of the running maximum, then at a maximum contact its subsequent increment equals physical occupation at the maximum of the restarted increment path.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8.

import Theorems.hex_c5.hex_9e.Thm_Kyprianou_Ch06_WorkerC3_physicalMeasureTranslate
import Theorems.hex_02.hex_41.Thm_Kyprianou_Ch06_WorkerC1_maximumRestartAtContact
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.occupationIncrementAtContact {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (g : NNReal → NNReal) (s r : NNReal)
    (hs : X s w = runningMaximum X s w)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hC : MeasurableSet (MaximumContactTimes X w))
    (hg : Monotone g)
    (hOcc : ∀ t, (g t : ENNReal) =
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
        (MaximumContactTimes X w ∩ Icc 0 t)) :
    let Y : NNReal → Omega → Real := fun t v => X (s+t) v-X s v
    ((g (s+r)-g s : NNReal) : ENNReal) =
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
        (MaximumContactTimes Y w ∩ Icc 0 r) := by
  sorry
