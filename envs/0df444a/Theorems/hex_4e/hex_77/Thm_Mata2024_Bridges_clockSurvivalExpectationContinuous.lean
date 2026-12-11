-- Prove2me | Theorems.hex_4e.hex_77.Thm_Mata2024_Bridges_clockSurvivalExpectationContinuous
-- name    : Mata2024.Bridges.clockSurvivalExpectationContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:42:16.823299+00:00
-- url     : https://prove2.me/theorems/4e77d6a3-a6af-5c8e-9ed8-a743acecca2d
-- title:
--   ClockSurvivalExpectationContinuous
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.clockSurvivalExpectationContinuous {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (T : ℝ→A→ℝ≥0∞) (V : A→ℝ≥0∞) (hmT : ∀ x,Measurable (T x)) (hmV : Measurable V)
    (x : ℝ) (hx : ∀ᵐ a ∂μ, ContinuousAt (fun y => T y a) x)
    (hV : ∀ᵐ a ∂μ,V a≠T x a) :
    ContinuousAt (fun y => ∫ a,if V a<T y a then (1:ℝ) else 0 ∂μ) x := by sorry
