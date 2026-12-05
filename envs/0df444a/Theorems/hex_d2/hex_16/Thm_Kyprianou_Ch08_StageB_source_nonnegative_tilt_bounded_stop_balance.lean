-- Prove2me | Theorems.hex_d2.hex_16.Thm_Kyprianou_Ch08_StageB_source_nonnegative_tilt_bounded_stop_balance
-- name    : Kyprianou.Ch08.StageB.source_nonnegative_tilt_bounded_stop_balance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:48:15.662944+00:00
-- url     : https://prove2.me/theorems/d2161e48-b192-59f8-8bd6-85316c308b30
-- title:
--   Exponential balance at an arbitrary bounded cap on a source stopping time
-- statement:
--   For a nonnegative Esscher tilt, the bounded stopped exponential value equals its time-zero value plus the integral of its exponential compensator before the cap.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_42.hex_4e.Thm_Kyprianou_Ch08_StageB_source_nonnegative_tilt_density_martingale
import Theorems.hex_36.hex_b6.Thm_Kyprianou_Ch08_StageB_bounded_stopped_martingale_exponential_weight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_nonnegative_tilt_bounded_stop_balance (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q θ r : ℝ) (hθ : 0 ≤ θ)
    (n : ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F τ) :
    let ρ := fun w => (min (τ w) (n : WithTop ℝ≥0)).untopD 0
    let V := fun (s : ℝ≥0) w => Real.exp (-q * (s : ℝ) + θ * (r + D.X s w))
    (∫ w, V (ρ w) w ∂P) =
      Real.exp (θ * r) + (ψ θ - q) * ∫ s in (0 : ℝ)..(n : ℝ),
        ∫ w in {w | (s.toNNReal : WithTop ℝ≥0) < τ w}, V s.toNNReal w ∂P := by sorry
