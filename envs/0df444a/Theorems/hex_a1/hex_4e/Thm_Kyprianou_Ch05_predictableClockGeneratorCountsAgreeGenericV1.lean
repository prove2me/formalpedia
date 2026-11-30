-- Prove2me | Theorems.hex_a1.hex_4e.Thm_Kyprianou_Ch05_predictableClockGeneratorCountsAgreeGenericV1
-- name    : Kyprianou.Ch05.predictableClockGeneratorCountsAgreeGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:29.358054+00:00
-- url     : https://prove2.me/theorems/a14e564f-3291-582a-bbf7-dcc8f97f5f36
-- title:
--   Generic mark-space extension: predictableClockGeneratorCountsAgree
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: predictableClockGeneratorCountsAgree.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson

theorem Kyprianou.Ch05.predictableClockGeneratorCountsAgreeGenericV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (hRect : ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, N.N omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A)
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (D : Set NNReal) (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hGen : (D = {0} ∧ MeasurableSet[F 0] A) ∨
      (∃ i : NNReal, D = Set.Ioi i ∧ MeasurableSet[F i] A)) :
    (∫⁻ w, N.N w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ
      (B ∩ C)) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
    (∫⁻ w, referenceIntensity levyMeasure
      ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ (B ∩ C)) *
      A.indicator (fun _ => (1 : ENNReal)) w ∂P) := by sorry
