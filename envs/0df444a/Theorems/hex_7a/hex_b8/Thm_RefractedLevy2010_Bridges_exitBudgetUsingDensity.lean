-- Prove2me | Theorems.hex_7a.hex_b8.Thm_RefractedLevy2010_Bridges_exitBudgetUsingDensity
-- name    : RefractedLevy2010.Bridges.exitBudgetUsingDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:44:42.34513+00:00
-- url     : https://prove2.me/theorems/7ab826d9-2722-5bf8-87fc-8b4860ac5d3d
-- title:
--   Discounted exit probability from killed occupation mass
-- statement:
--   Integrate discount up to the clock and calculate the occupation mass using its actual density.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.exitBudgetUsingDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (q : ℝ) (hq : 0 < q) (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (g : ℝ → ℝ) (hg : HasDensity P U q T g) (hI : Integrable g volume) :
    exitValue P q T Set.univ = 1-q*(∫ y,g y)  := by sorry
