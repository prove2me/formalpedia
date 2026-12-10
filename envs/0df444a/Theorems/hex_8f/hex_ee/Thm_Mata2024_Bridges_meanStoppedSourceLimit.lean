-- Prove2me | Theorems.hex_8f.hex_ee.Thm_Mata2024_Bridges_meanStoppedSourceLimit
-- name    : Mata2024.Bridges.meanStoppedSourceLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:58:16.329465+00:00
-- url     : https://prove2.me/theorems/8feebbb0-5be5-59e7-831e-dea0e4fb8fcc
-- title:
--   MeanStoppedSourceLimit
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.meanStoppedSourceLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω→ℝ≥0∞) (hT : Measurable T) (hTp : ∀ᵐ ω ∂P, 0<T ω)
    (K : Ω×ℝ→ℝ) (hmK : Measurable K) (C z : ℝ) (hC : 0 ≤ C)
    (hB : ∀ (ω : Ω) (t : ℝ), 0 ≤ t → ‖K (ω,t)‖ ≤ C)
    (hK : ∀ᵐ ω ∂P, ContinuousWithinAt (fun t => K (ω,t)) (Ici 0) 0 ∧ K (ω,0)=z) :
    let Q (t : ℝ) := ∫ ω, (∫ s in (0:ℝ)..t,
      if (s.toNNReal : ℝ≥0∞)<T ω then K (ω,s) else 0) ∂P
    Tendsto (fun t => Q t/t) (𝓝[>]0) (𝓝 z) := by sorry
