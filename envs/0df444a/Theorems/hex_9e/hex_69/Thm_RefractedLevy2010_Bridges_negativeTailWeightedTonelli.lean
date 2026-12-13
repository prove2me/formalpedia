-- Prove2me | Theorems.hex_9e.hex_69.Thm_RefractedLevy2010_Bridges_negativeTailWeightedTonelli
-- name    : RefractedLevy2010.Bridges.negativeTailWeightedTonelli
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:40:46.683874+00:00
-- url     : https://prove2.me/theorems/9e698693-9b30-5d5c-8b8e-f3dbe36067c9
-- title:
--   Layer-cake identity for an arbitrary integrable nonnegative negative-tail weight
-- statement:
--   Layer-cake identity for an arbitrary integrable nonnegative negative-tail weight.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.negativeTailWeightedTonelli (ν : Measure ℝ) [SigmaFinite ν]
    (hs : ν (Ici (0:ℝ))=0)
    (htail : ∀ y>0,ν (Iio (-y))<⊤)
    (g : ℝ → ℝ) (hg : Measurable g) (hn : ∀ y>0,0≤g y)
    (hLoc : ∀ a>0, IntegrableOn g (Ioo (0:ℝ) a))
    (hJ : Integrable (fun z : ℝ => ∫ y in Ioo (0:ℝ) (-z),g y) ν) :
    IntegrableOn (fun y => g y*(ν (Iio (-y))).toReal) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ),g y*(ν (Iio (-y))).toReal)
      = ∫ z,(∫ y in Ioo (0:ℝ) (-z),g y) ∂ν  := by sorry
