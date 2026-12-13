-- Prove2me | Theorems.hex_d5.hex_8f.Thm_RefractedLevy2010_Bridges_weightedNegativeBandCadlag
-- name    : RefractedLevy2010.Bridges.weightedNegativeBandCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:46.574825+00:00
-- url     : https://prove2.me/theorems/d58faed6-a68f-565d-ae2a-9de2df83ad19
-- title:
--   A genuine weighted negative-mark cumulative path is cadlag and nonincreasing
-- statement:
--   A genuine weighted negative-mark cumulative path is cadlag and nonincreasing.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths

open MeasureTheory Set Filter BellWilliams2001.ThresholdPolicy
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.weightedNegativeBandCadlag (M : Measure (ℝ × ℝ)) (A : Set ℝ) (hA : MeasurableSet A)
    (hAn : A ⊆ Icc (-1:ℝ) 0) (hM : ∀ t : ℝ,M (Ioc 0 t ×ˢ A)<⊤) :
    let f (t : ℝ) := ∫ z in Ioc 0 t ×ˢ A,z.2 ∂M
    IsCadlag f ∧ Monotone (fun t => -f t) ∧ f 0=0  := by sorry
