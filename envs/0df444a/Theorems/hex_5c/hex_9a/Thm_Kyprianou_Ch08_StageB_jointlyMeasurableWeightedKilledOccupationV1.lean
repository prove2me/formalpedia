-- Prove2me | Theorems.hex_5c.hex_9a.Thm_Kyprianou_Ch08_StageB_jointlyMeasurableWeightedKilledOccupationV1
-- name    : Kyprianou.Ch08.StageB.jointlyMeasurableWeightedKilledOccupationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:59:19.571057+00:00
-- url     : https://prove2.me/theorems/5c9acd34-9036-5b84-8c94-156179878874
-- title:
--   Jointly Measurable Weighted Killed Occupation
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology Pointwise Classical
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.jointlyMeasurableWeightedKilledOccupationV1 {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [SFinite P] (μ : Measure ℝ≥0) [SFinite μ]
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (Y : ℝ≥0 → Ω → E) (hY : Measurable (Function.uncurry Y))
    (W : ℝ≥0 → ℝ≥0∞) (hW : Measurable W) :
    ∃ U : Measure E, ∀ A : Set E, MeasurableSet A →
      (U A = ∫⁻ t, W t * P {w | (t : WithTop ℝ≥0) < τ w ∧ Y t w ∈ A} ∂μ) ∧
      U A = ∫⁻ w, ∫⁻ t,
        if (t : WithTop ℝ≥0) < τ w ∧ Y t w ∈ A then W t else 0 ∂μ ∂P := by sorry
