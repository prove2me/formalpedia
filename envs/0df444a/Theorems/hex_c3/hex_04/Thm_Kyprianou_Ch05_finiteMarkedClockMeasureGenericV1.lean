-- Prove2me | Theorems.hex_c3.hex_04.Thm_Kyprianou_Ch05_finiteMarkedClockMeasureGenericV1
-- name    : Kyprianou.Ch05.finiteMarkedClockMeasureGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:19.622164+00:00
-- url     : https://prove2.me/theorems/c304a57e-bdb7-5495-b4fa-e9c468075c95
-- title:
--   Generic mark-space extension: finiteMarkedClockMeasure
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: finiteMarkedClockMeasure.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.finiteMarkedClockMeasureGenericV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (hR : ∀ S : Set (Real × E), MeasurableSet S →
      Measurable (fun w => R w S))
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (hFin : ∀ᵐ w ∂P, R w (Set.Icc (0 : Real) (t : Real) ×ˢ B) ≠ ⊤) :
    ∃ M : @Measure ((NNReal × Omega) × E) (F.predictable.prod inferInstance),
      ∀ f : ((NNReal × Omega) × E) → ENNReal, Measurable[F.predictable.prod inferInstance] f →
        AEMeasurable (fun w => ∫⁻ z in (Set.Icc (0 : Real) (t : Real) ×ˢ B),
          f ((z.1.toNNReal, w), z.2) ∂(R w)) P ∧
        (∫⁻ p, f p ∂M) = (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ B,
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P) := by sorry
