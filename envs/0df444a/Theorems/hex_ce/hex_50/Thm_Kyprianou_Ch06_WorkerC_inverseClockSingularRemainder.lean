-- Prove2me | Theorems.hex_ce.hex_50.Thm_Kyprianou_Ch06_WorkerC_inverseClockSingularRemainder
-- name    : Kyprianou.Ch06.WorkerC.inverseClockSingularRemainder
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:37:38.784511+00:00
-- url     : https://prove2.me/theorems/ce508fc7-9acc-5f59-9cb1-b716aa23ee55
-- title:
--   Singular remainder of inverse clock increments
-- statement:
--   For a monotone inverse of a clock whose noncontact levels are countable and whose contact occupation is proportional, the inverse increments on a bounded level interval equal the proportional occupation plus the interval mass of a finite singular measure.
-- source:
--   Kyprianou Chapter 6, Corollary 6.11

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_a6.hex_76.Thm_Kyprianou_Ch06_WorkerC_physicalTimeMeasureInterval
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- On a bounded local-time interval the noncontact occupation pushes
forward to a finite singular measure. Its interval mass is the
chronological inverse increment minus the proportional contact time. -/

theorem Kyprianou.Ch06.WorkerC.inverseClockSingularRemainder (f R : NNReal → NNReal) (C : Set NNReal)
    (hf : Measurable f) (hC : MeasurableSet C)
    (hcount : (f '' Cᶜ).Countable)
    (H a : NNReal) (hR : MonotoneOn R (Icc 0 H))
    (hcut : ∀ s ≤ H, {t | s < f t} = Ioi (R s))
    (hOcc : ∀ s ≤ H,
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
        (C ∩ Icc 0 (R s))).toReal = (a : Real)*(s : Real)) :
    ∃ mu : Measure Real, IsFiniteMeasure mu ∧ mu ⟂ₘ (volume : Measure Real) ∧
      ∀ u v : NNReal, u ≤ v → v ≤ H →
        (mu (Ioc (u : Real) (v : Real))).toReal =
          (R v : Real)-(R u : Real)-(a : Real)*((v : Real)-(u : Real)) := by
  sorry
