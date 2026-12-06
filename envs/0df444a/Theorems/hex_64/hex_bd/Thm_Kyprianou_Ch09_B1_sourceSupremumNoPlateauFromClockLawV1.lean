-- Prove2me | Theorems.hex_64.hex_bd.Thm_Kyprianou_Ch09_B1_sourceSupremumNoPlateauFromClockLawV1
-- name    : Kyprianou.Ch09.B1.sourceSupremumNoPlateauFromClockLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:20:30.351164+00:00
-- url     : https://prove2.me/theorems/64bd454c-82a6-5d1d-80e2-6751c5b57770
-- title:
--   Atomless exponential-clock observation excludes a plateau
-- statement:
--   If a path functional at an independent exponential clock has atomless marginal at a fixed level, its time trajectory has no full interval on that level almost surely.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- An atomless supremum at an independent exponential observation time
rules out all time intervals of constancy at any fixed level, simultaneously
over the endpoints, almost surely. -/

theorem Kyprianou.Ch09.B1.sourceSupremumNoPlateauFromClockLawV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ℝ≥0 → Ω → ℝ) (q φ x : ℝ) (hq : 0 < q)
    (hM : AEMeasurable (fun p : Ω × ℝ => R p.2.toNNReal p.1) (P.prod (expMeasure q)))
    (hLaw : (P.prod (expMeasure q)).map (fun p : Ω × ℝ => R p.2.toNNReal p.1) = expMeasure φ) :
    ∀ᵐ w ∂P, ∀ a b : ℝ≥0, a < b → ∃ r ∈ Ioo a b, R r w ≠ x := by sorry
