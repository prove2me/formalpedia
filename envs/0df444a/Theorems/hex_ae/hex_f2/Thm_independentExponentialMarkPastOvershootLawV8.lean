-- Prove2me | Theorems.hex_ae.hex_f2.Thm_independentExponentialMarkPastOvershootLawV8
-- name    : independentExponentialMarkPastOvershootLawV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:09:14.131145+00:00
-- url     : https://prove2.me/theorems/aef21e7b-4604-547f-93fd-e1bf73489ec4
-- title:
--   Overshoot law for an independent exponential mark on the original space
-- statement:
--   On the original probability space, the residual of an exponential mark independent of the past retains the mark law on crossing a past-measurable threshold, including when restricted to a given past event.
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

theorem independentExponentialMarkPastOvershootLawV8
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Ω → A) (mark : Ω → NNReal)
    (hPast : Measurable past) (hMark : Measurable mark)
    (hInd : Measure.map (fun w => (past w,mark w)) P =
      (Measure.map past P).prod (Measure.map mark P))
    (rate : ℝ) (hExp : ∀ u : NNReal,
      P {w | u < mark w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (r : A → NNReal) (hr : Measurable r) (S : Set A) (hS : MeasurableSet S) :
    let C : Set Ω := {w | past w ∈ S ∧ r (past w) < mark w}
    Measure.map (fun w => mark w - r (past w)) (P.restrict C) =
      (P C) • Measure.map mark P := by sorry
