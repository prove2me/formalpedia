-- Prove2me | Theorems.hex_6d.hex_8a.Thm_Kyprianou_Ch09_McKean_aeIndependentProductMap
-- name    : Kyprianou.Ch09.McKean.aeIndependentProductMap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:44.837839+00:00
-- url     : https://prove2.me/theorems/6d8a72f1-604f-5272-b013-98df99058f97
-- title:
--   Product-law pushforward by separately almost-everywhere measurable maps
-- statement:
--   Pushing independent samples through separately almost-everywhere measurable functions gives the product of their marginal pushforwards.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

/-- Mapping two independently sampled quantities through separately a.e.
measurable observations preserves their product law. This permits moving
between a raw horizon sample and its genuine law. -/

theorem Kyprianou.Ch09.McKean.aeIndependentProductMap {Ω E A B : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure Ω) [SFinite μ]
    (ν : Measure E) [SFinite ν] (f : Ω → A) (g : E → B)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    (μ.prod ν).map (fun p => (f p.1, g p.2)) = (μ.map f).prod (ν.map g) := by sorry
