-- Prove2me | Theorems.hex_69.hex_fd.Thm_RefractedLevy2010_Bridges_discountedOccupationSplit
-- name    : RefractedLevy2010.Bridges.discountedOccupationSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:49:40.309221+00:00
-- url     : https://prove2.me/theorems/69fde87d-25b7-5b48-807d-144186641c46
-- title:
--   Split deterministic discounted occupation at a restart time
-- statement:
--   Remove the time singleton, translate the post-restart time integral, and factor the discount at the restart.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.discountedOccupationSplit (F : ℝ → ℝ) (hF : Measurable F) (B : Set ℝ) (hB : MeasurableSet B)
    (q : ℝ) (T K : ℝ≥0∞) (s : ℝ) (hs : 0 ≤ s)
    (K' : ℝ≥0∞) (hT : T < K → T = ENNReal.ofReal s)
    (hK : T < K → ∀ u > 0, ENNReal.ofReal (s+u) < K ↔ ENNReal.ofReal u < K') :
    (∫⁻ t in Ioi (0 : ℝ), if F t ∈ B ∧ ENNReal.ofReal t < K then
        ENNReal.ofReal (Real.exp (-q*t)) else 0) =
      (∫⁻ t in Ioi (0 : ℝ), if F t ∈ B ∧ ENNReal.ofReal t < min T K then
        ENNReal.ofReal (Real.exp (-q*t)) else 0) +
      if T < K then ENNReal.ofReal (Real.exp (-q*s)) *
        (∫⁻ t in Ioi (0 : ℝ), if F (s+t) ∈ B ∧ ENNReal.ofReal t < K' then
          ENNReal.ofReal (Real.exp (-q*t)) else 0) else 0  := by sorry
