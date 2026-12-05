-- Prove2me | Theorems.hex_ab.hex_f2.Thm_Kyprianou_Ch08_StageB_strictKilledOccupationIntegratesInclusiveLeftLimit
-- name    : Kyprianou.Ch08.StageB.strictKilledOccupationIntegratesInclusiveLeftLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:16:11.760621+00:00
-- url     : https://prove2.me/theorems/abf22d8f-6422-56f8-bb86-144f74888c5b
-- title:
--   Strict killed occupation integrates inclusive pre-jump tests
-- statement:
--   Let the killed occupation measure be specified by its discounted set masses before a measurable strict ruin time. Against any nonnegative measurable reserve test, its integral also equals the time-probability integral of the test on the left-limit reserve with the inclusive ruin mask. Physical time is atomless, and each reserve path has countably many discontinuities.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.strictKilledOccupationIntegratesInclusiveLeftLimit {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace E] [T2Space E]
    (ν : Measure ℝ≥0) [SFinite ν] [NullSingletonClass ν]
    (P : Measure Ω) [SFinite P]
    (q : ℝ≥0 → ℝ≥0∞) (hq : Measurable q)
    (Y L : ℝ≥0 × Ω → E) (hY : Measurable Y) (hL : Measurable L)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (hCount : ∀ w : Ω, {t : ℝ≥0 | ¬ ContinuousAt (fun s => Y (s,w)) t}.Countable)
    (hLeft : ∀ (w : Ω) (t : ℝ≥0), 0 < t →
      Tendsto (fun s => Y (s,w)) (𝓝[<] t) (𝓝 (L (t,w))))
    (U : Measure E)
    (hU : ∀ A : Set E, MeasurableSet A →
      U A = ∫⁻ t, q t * P {w | (t : WithTop ℝ≥0) < τ w ∧ Y (t,w) ∈ A} ∂ν)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂U) =
      ∫⁻ t, q t * (∫⁻ w,
        if (t : WithTop ℝ≥0) ≤ τ w then g (L (t,w)) else 0 ∂P) ∂ν := by sorry
