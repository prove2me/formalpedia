-- Prove2me | Theorems.hex_77.hex_48.Thm_RefractedLevy2010_Bridges_occupationIntervalsDetermineDensity
-- name    : RefractedLevy2010.Bridges.occupationIntervalsDetermineDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:46:30.073305+00:00
-- url     : https://prove2.me/theorems/77483fd7-4768-5ae8-ae1c-3fca9cf203f5
-- title:
--   Closed interval values determine the full discounted occupation measure
-- statement:
--   The occupation measure is the pushforward of finite discounted path-time measure. Equality on bounded closed intervals extends to all Borel sets.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.occupationIntervalsDetermineDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (q : ℝ) (hq : 0 < q) (g : ℝ → ℝ)
    (hg : Measurable g) (hg0 : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hI : ∀ l u : ℝ, l ≤ u →
      occupation P U q (fun _ => ⊤) (Icc l u) = ∫⁻ y in Icc l u, ENNReal.ofReal (g y)) :
    HasDensity P U q (fun _ => ⊤) g  := by sorry
