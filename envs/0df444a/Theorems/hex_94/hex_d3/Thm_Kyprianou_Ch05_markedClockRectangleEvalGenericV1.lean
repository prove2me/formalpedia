-- Prove2me | Theorems.hex_94.hex_d3.Thm_Kyprianou_Ch05_markedClockRectangleEvalGenericV1
-- name    : Kyprianou.Ch05.markedClockRectangleEvalGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:22.105825+00:00
-- url     : https://prove2.me/theorems/94d3aa3c-d425-4935-9c19-fe4ffcaaed4c
-- title:
--   Generic mark-space extension: markedClockRectangleEval
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: markedClockRectangleEval.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.markedClockRectangleEvalGenericV1
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (R : Omega → Measure (Real × E))
    (t : NNReal) (B : Set E) (hB : MeasurableSet B)
    (M : @Measure ((NNReal × Omega) × E) (F.predictable.prod inferInstance))
    (hM : ∀ f : ((NNReal × Omega) × E) → ENNReal, Measurable[F.predictable.prod inferInstance] f →
      (∫⁻ p, f p ∂M) = (∫⁻ w, ∫⁻ z in Set.Icc (0 : Real) (t : Real) ×ˢ B,
        f ((z.1.toNNReal, w), z.2) ∂(R w) ∂P))
    (D : Set NNReal) (hD : MeasurableSet D)
    (A : Set Omega) (C : Set E) (hC : MeasurableSet C)
    (hDC : MeasurableSet[F.predictable.prod inferInstance] ((D ×ˢ A) ×ˢ C)) :
    M ((D ×ˢ A) ×ˢ C) =
      ∫⁻ w, R w ((Set.Icc (0 : Real) (t : Real) ∩ Real.toNNReal ⁻¹' D) ×ˢ (B ∩ C)) *
        A.indicator (fun _ => (1 : ENNReal)) w ∂P := by sorry
