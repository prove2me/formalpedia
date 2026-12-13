-- Prove2me | Theorems.hex_c6.hex_e6.Thm_RefractedLevy2010_Bridges_boundedBandOccupationFunctional
-- name    : RefractedLevy2010.Bridges.boundedBandOccupationFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:51:48.757752+00:00
-- url     : https://prove2.me/theorems/c6e67254-4495-50ce-8930-75437be948a9
-- title:
--   Bounded measurable discounted band occupation path functional
-- statement:
--   Use rational entrance clocks and jointly measurable evaluation. Integrable exponential time weighting gives a uniform bound independently of the path.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.boundedBandOccupationFunctional (q a l : ℝ) (hq : 0 < q) (B : Set ℝ) (hB : MeasurableSet B) :
    ∃ (C : ℝ) (G : (ℝ≥0 → ℝ) → ℝ), 0 < C ∧ Measurable G ∧
      (∀ f, 0 ≤ G f ∧ G f ≤ 1) ∧
      ∀ (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
      let U : ℝ≥0 → Unit → ℝ := fun t _ => f t
      let K := min (lower U l ()) (upper U a ())
      (∫⁻ t in Ioi (0 : ℝ), if f t.toNNReal ∈ B ∧ ENNReal.ofReal t < K then
        ENNReal.ofReal (Real.exp (-q*t)) else 0) = ENNReal.ofReal (C * G f)  := by sorry
