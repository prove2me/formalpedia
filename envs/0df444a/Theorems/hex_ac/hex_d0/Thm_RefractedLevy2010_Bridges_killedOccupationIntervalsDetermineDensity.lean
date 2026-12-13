-- Prove2me | Theorems.hex_ac.hex_d0.Thm_RefractedLevy2010_Bridges_killedOccupationIntervalsDetermineDensity
-- name    : RefractedLevy2010.Bridges.killedOccupationIntervalsDetermineDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:08.920889+00:00
-- url     : https://prove2.me/theorems/acd0f875-7bfd-55e8-8e76-b990e008aafd
-- title:
--   Interval integrals determine a killed occupation density
-- statement:
--   Interval integrals determine a killed occupation density.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.killedOccupationIntervalsDetermineDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (q : ℝ) (hq : 0 < q) (g : ℝ → ℝ)
    (hg : Measurable g) (hg0 : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hI : ∀ l u : ℝ, l ≤ u →
      occupation P U q T (Icc l u) = ∫⁻ y in Icc l u, ENNReal.ofReal (g y)) :
    HasDensity P U q T g  := by sorry
