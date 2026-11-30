-- Prove2me | Theorems.hex_79.hex_8b.Thm_Kyprianou_Ch05_predictableRectangleCountFactorisationGenericV1
-- name    : Kyprianou.Ch05.predictableRectangleCountFactorisationGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:27.192341+00:00
-- url     : https://prove2.me/theorems/798b1d36-ae78-43f8-9128-92a5412b02e7
-- title:
--   Generic mark-space extension: predictableRectangleCountFactorisation
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: predictableRectangleCountFactorisation.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson

theorem Kyprianou.Ch05.predictableRectangleCountFactorisationGenericV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (hFuture : ∀ (u v : NNReal) (B : Set E),
      u ≤ v → MeasurableSet B →
      ProbabilityTheory.Indep
        (MeasurableSpace.comap
          (fun w => N.N w (Set.Ioc (u : Real) (v : Real) ×ˢ B))
          inferInstance) (F u) P) :
    ∀ (u v : NNReal) (B : Set E) (A : Set Omega),
      u ≤ v → MeasurableSet B → MeasurableSet[F u] A →
      (∫⁻ omega, N.N omega (Set.Ioc (u : Real) (v : Real) ×ˢ B) *
        A.indicator (fun _ => (1 : ENNReal)) omega ∂P) =
      referenceIntensity levyMeasure (Set.Ioc (u : Real) (v : Real) ×ˢ B) * P A := by sorry
