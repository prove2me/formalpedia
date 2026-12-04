-- Prove2me | Theorems.hex_84.hex_b0.Thm_independentLifetimeAveragesCountableMarkIndicatorsV1
-- name    : independentLifetimeAveragesCountableMarkIndicatorsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:42:16.312174+00:00
-- url     : https://prove2.me/theorems/84b0e3f3-e86c-50c9-b2f2-7f9cb2ae2505
-- title:
--   Independent lifetime averages countable mark indicators
-- statement:
--   For a countable family of measurable time coordinates and selection events, the extended mean of the number of selected marks surviving an independent lifetime is the mean of their survival-weighted sum. This identity applies to infinite expectations as well.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Complex.Exponential
open Set Filter MeasureTheory
open scoped ENNReal NNReal
set_option autoImplicit false
open Classical

theorem independentLifetimeAveragesCountableMarkIndicatorsV1
    {Ω I : Type} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) [SigmaFinite P]
    (mu : Measure (WithTop NNReal)) [IsProbabilityMeasure mu]
    (t : I → Ω → NNReal) (hT : ∀ i, Measurable (t i))
    (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (eta : ℝ) (hLife : ∀ s : NNReal,
      mu (Ioi (s : WithTop NNReal)) = ENNReal.ofReal (Real.exp (-eta*(s:ℝ)))) :
    (∫⁻ z : Ω × WithTop NNReal, ∑' i : I,
      if z.1 ∈ A i ∧ (t i z.1 : WithTop NNReal) < z.2 then (1:ENNReal) else 0 ∂(P.prod mu)) =
    ∫⁻ w, ∑' i : I, if w ∈ A i then ENNReal.ofReal (Real.exp (-eta*(t i w:ℝ))) else 0 ∂P := by sorry
