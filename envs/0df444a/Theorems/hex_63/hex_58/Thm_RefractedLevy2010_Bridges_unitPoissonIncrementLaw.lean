-- Prove2me | Theorems.hex_63.hex_58.Thm_RefractedLevy2010_Bridges_unitPoissonIncrementLaw
-- name    : RefractedLevy2010.Bridges.unitPoissonIncrementLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:18:44.461256+00:00
-- url     : https://prove2.me/theorems/635836b3-6844-5788-ac40-9ee0dc8aeeaa
-- title:
--   Exact real increment distribution of a unit Poisson process
-- statement:
--   Exact real increment distribution of a unit Poisson process.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

theorem RefractedLevy2010.Bridges.unitPoissonIncrementLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : Ω → ℝ → ℝ)
    (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    P.map (fun ω => N ω t-N ω s) =
      (poissonMeasure (t-s).toNNReal).map (fun n : ℕ => (n:ℝ))  := by sorry
