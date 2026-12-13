-- Prove2me | Theorems.hex_92.hex_80.Thm_RefractedLevy2010_Bridges_weightedACTailParts
-- name    : RefractedLevy2010.Bridges.weightedACTailParts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:04:58.902511+00:00
-- url     : https://prove2.me/theorems/92803ada-ff8e-5075-ae65-020b84cfaeac
-- title:
--   Weighted tail integration by parts for locally absolutely continuous functions
-- statement:
--   Weighted tail integration by parts for locally absolutely continuous functions.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.weightedACTailParts (H : ℝ → ℝ) (r b : ℝ)
    (hAC : ∀ t≥b, AbsolutelyContinuousOnInterval H b t)
    (hH : IntegrableOn (fun z => Real.exp (-r*z)*H z) (Ioi b))
    (hD : IntegrableOn (fun z => Real.exp (-r*z)*deriv H z) (Ioi b)) :
    (∫ z in Ioi b,Real.exp (-r*z)*deriv H z)
      = r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b  := by sorry
