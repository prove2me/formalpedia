-- Prove2me | Theorems.hex_78.hex_7f.Thm_RefractedLevy2010_Bridges_contactTranslation
-- name    : RefractedLevy2010.Bridges.contactTranslation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:20:13.959159+00:00
-- url     : https://prove2.me/theorems/787ff8a0-b1f3-57a1-8659-dd3cdf7477c8
-- title:
--   Translated contact overlap tends to the original contact measure
-- statement:
--   For a measurable set bounded in time, translating time by a small amount changes its sections by a vanishing measure. This transfers to the product by dominated convergence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff

theorem RefractedLevy2010.Bridges.contactTranslation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set (ℝ × Ω)) (hA : MeasurableSet A) (T : ℝ)
    (hT : ∀ z ∈ A, z.1 ∈ Icc 0 T) :
    Tendsto (fun h : ℝ =>
      (volume.prod P) (A ∩ (fun z : ℝ × Ω => (z.1+h,z.2)) ⁻¹' A)) (𝓝 0)
      (𝓝 ((volume.prod P) A))  := by sorry
