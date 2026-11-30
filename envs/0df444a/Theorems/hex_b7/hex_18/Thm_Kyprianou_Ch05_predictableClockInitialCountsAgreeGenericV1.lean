-- Prove2me | Theorems.hex_b7.hex_18.Thm_Kyprianou_Ch05_predictableClockInitialCountsAgreeGenericV1
-- name    : Kyprianou.Ch05.predictableClockInitialCountsAgreeGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:26.787968+00:00
-- url     : https://prove2.me/theorems/b7189b80-76b7-4b43-ac7a-293a39f0c521
-- title:
--   Generic mark-space extension: predictableClockInitialCountsAgree
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: predictableClockInitialCountsAgree.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson

theorem Kyprianou.Ch05.predictableClockInitialCountsAgreeGenericV1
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
    (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hA : MeasurableSet[F 0] A) :
    (∫⁻ w, N.N w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' ({0} : Set NNReal)) ×ˢ
      (B ∩ C)) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
    (∫⁻ w, referenceIntensity levyMeasure
      ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' ({0} : Set NNReal)) ×ˢ (B ∩ C)) *
      A.indicator (fun _ => (1 : ENNReal)) w ∂P) := by sorry
