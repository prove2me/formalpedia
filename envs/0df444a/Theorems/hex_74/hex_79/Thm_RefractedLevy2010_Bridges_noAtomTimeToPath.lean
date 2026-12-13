-- Prove2me | Theorems.hex_74.hex_79.Thm_RefractedLevy2010_Bridges_noAtomTimeToPath
-- name    : RefractedLevy2010.Bridges.noAtomTimeToPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:27:01.132778+00:00
-- url     : https://prove2.me/theorems/7479d3ab-48e9-5adb-a5a7-81b17ad0ce56
-- title:
--   Time-almost-everywhere absence of a level atom implies zero occupation pathwise
-- statement:
--   Use Tonelli across the jointly measurable time and sample coordinates.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.noAtomTimeToPath {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U)) (a : ℝ)
    (h : NoOccupationAtom P U a) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t.toNNReal ω ≠ a  := by sorry
