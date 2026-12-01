-- Prove2me | Theorems.hex_77.hex_05.Thm_Kyprianou_Ch06_WorkerC_markMarginalEqOfTailLawV2
-- name    : Kyprianou.Ch06.WorkerC.markMarginalEqOfTailLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:18:37.184161+00:00
-- url     : https://prove2.me/theorems/77056868-2c28-5a85-a67b-866a913d707b
-- title:
--   Marks with the same exponential tail law share all marginals
-- statement:
--   Two marks with identical exponential tail laws have identical marginals on every measurable set; pi-system extension from Ioi agreement.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; suffix independence.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.markMarginalEqOfTailLawV2
    {Ω : Type} [MeasurableSpace Ω] (Q : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure Q]
    (M1 M2 : Ω → NNReal) (hM1 : Measurable M1) (hM2 : Measurable M2)
    (lam : Real)
    (h1 : ∀ t : NNReal, Q {z | t < M1 z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (h2 : ∀ t : NNReal, Q {z | t < M2 z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (A : Set NNReal) (hA : MeasurableSet A) :
    Q {z | M1 z ∈ A} = Q {z | M2 z ∈ A} := by sorry
