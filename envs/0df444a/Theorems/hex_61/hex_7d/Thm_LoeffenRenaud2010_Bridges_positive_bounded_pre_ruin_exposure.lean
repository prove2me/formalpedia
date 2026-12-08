-- Prove2me | Theorems.hex_61.hex_7d.Thm_LoeffenRenaud2010_Bridges_positive_bounded_pre_ruin_exposure
-- name    : LoeffenRenaud2010.Bridges.positive_bounded_pre_ruin_exposure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:46:38.584742+00:00
-- url     : https://prove2.me/theorems/617d9bc0-bc34-5c7f-977a-e31fce5983fa
-- title:
--   Positive survival probability gives strictly positive bounded pre-ruin exposure
-- statement:
--   A positive-survival rectangle in time and sample space is covered by the countably many pre-reserve caps.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.positive_bounded_pre_ruin_exposure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → ℝ≥0∞) (Z : ℝ≥0 × Ω → ℝ)
    (hZ : ∀ (t : ℝ≥0) (w : Ω), 0 < t → (t : ℝ≥0∞) ≤ τ w → 0 ≤ Z (t,w))
    (hpos : 0 < P {w | 0 < τ w}) :
    let μT := ((volume : Measure ℝ).restrict (Icc 0 1)).map Real.toNNReal
    ∃ n : ℕ, 0 < (μT.prod P) {p : ℝ≥0 × Ω |
      0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ τ p.2 ∧ 0 ≤ Z p ∧ Z p ≤ (n : ℝ)} := by
  sorry
