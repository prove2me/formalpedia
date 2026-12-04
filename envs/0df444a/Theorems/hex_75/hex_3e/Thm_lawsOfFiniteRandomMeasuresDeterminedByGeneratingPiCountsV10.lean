-- Prove2me | Theorems.hex_75.hex_3e.Thm_lawsOfFiniteRandomMeasuresDeterminedByGeneratingPiCountsV10
-- name    : lawsOfFiniteRandomMeasuresDeterminedByGeneratingPiCountsV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:51:01.954026+00:00
-- url     : https://prove2.me/theorems/753ea387-3164-5a3f-a6d6-77c876804e9b
-- title:
--   Finite random measure laws determined by joint generating counts
-- statement:
--   The law of an almost surely finite random measure is determined by the joint evaluation laws on finite families from any generating pi-system containing the full space. This does not assume a countably generated mark space.
-- source:
--   Kyprianou Chapter 6 Theorem 6.15

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Projective
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem lawsOfFiniteRandomMeasuresDeterminedByGeneratingPiCountsV10
    {E : Type} [mE : MeasurableSpace E] (S : Set (Set E))
    (hgen : mE = MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    (hu : Set.univ ∈ S)
    (P Q : Measure (Measure E)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : ∀ᵐ μ ∂P, μ Set.univ ≠ ⊤) (hQ : ∀ᵐ μ ∂Q, μ Set.univ ≠ ⊤)
    (hLaw : ∀ I : Finset S,
      Measure.map (fun (μ : Measure E) (i : I) => μ i.val.val) P =
      Measure.map (fun (μ : Measure E) (i : I) => μ i.val.val) Q) : P = Q := by sorry
