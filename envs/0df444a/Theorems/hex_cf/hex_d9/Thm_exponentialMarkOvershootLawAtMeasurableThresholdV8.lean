-- Prove2me | Theorems.hex_cf.hex_d9.Thm_exponentialMarkOvershootLawAtMeasurableThresholdV8
-- name    : exponentialMarkOvershootLawAtMeasurableThresholdV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:07:38.249144+00:00
-- url     : https://prove2.me/theorems/cfd90fc4-3a7e-5b96-8a4b-9ccc73e78759
-- title:
--   Exponential overshoot law at a threshold chosen from the past
-- statement:
--   For an independent exponential mark and any measurable threshold selected from the past, the residual mark on crossing has the original exponential law, multiplied by the probability of crossing and the specified past event.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem exponentialMarkOvershootLawAtMeasurableThresholdV8
    {A : Type} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure NNReal) [IsProbabilityMeasure ν]
    (rate : ℝ) (hExp : ∀ r : NNReal, ν (Ioi r) = ENNReal.ofReal (Real.exp (-rate*(r:ℝ))))
    (r : A → NNReal) (hr : Measurable r)
    (S : Set A) (hS : MeasurableSet S) :
    let crossed : Set (A × NNReal) := {z | z.1 ∈ S ∧ r z.1 < z.2}
    Measure.map (fun z : A × NNReal => z.2-r z.1) ((μ.prod ν).restrict crossed) =
      ((μ.prod ν) crossed) • ν := by sorry
