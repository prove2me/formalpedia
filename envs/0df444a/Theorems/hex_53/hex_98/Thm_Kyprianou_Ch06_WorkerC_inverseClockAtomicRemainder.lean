-- Prove2me | Theorems.hex_53.hex_98.Thm_Kyprianou_Ch06_WorkerC_inverseClockAtomicRemainder
-- name    : Kyprianou.Ch06.WorkerC.inverseClockAtomicRemainder
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T13:13:51.907338+00:00
-- url     : https://prove2.me/theorems/53980cb3-f3ed-5e3a-bed3-16728a651a3f
-- title:
--   Inverse clock countably supported excursion remainder
-- statement:
--   For a measurable clock with countably many noncontact levels and finite inverse cuts, the chronological inverse increments minus accumulated contact occupation increments are the interval masses of a finite measure supported on a countable set.
-- source:
--   Kyprianou (2006), Theorem 6.8, supporting measure decomposition.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_a6.hex_76.Thm_Kyprianou_Ch06_WorkerC_physicalTimeMeasureInterval
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- On a bounded local-time interval the noncontact occupation pushes
forward to a finite singular measure. Its interval mass is the
chronological inverse increment minus the actual contact time. -/

theorem Kyprianou.Ch06.WorkerC.inverseClockAtomicRemainder (f R : NNReal → NNReal) (C : Set NNReal)
    (hf : Measurable f) (hC : MeasurableSet C)
    (hcount : (f '' Cᶜ).Countable)
    (H : NNReal) (B : NNReal → NNReal) (hR : MonotoneOn R (Icc 0 H))
    (hcut : ∀ s ≤ H, {t | s < f t} = Ioi (R s))
    (hOcc : ∀ s ≤ H,
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
        (C ∩ Icc 0 (R s))).toReal = (B s : Real)) :
    ∃ mu : Measure Real, IsFiniteMeasure mu ∧ (∃ D : Set Real, D.Countable ∧ mu Dᶜ = 0) ∧
      ∀ u v : NNReal, u ≤ v → v ≤ H →
        (mu (Ioc (u : Real) (v : Real))).toReal =
          (R v : Real)-(R u : Real)-((B v : Real)-(B u : Real)) := by
  sorry
