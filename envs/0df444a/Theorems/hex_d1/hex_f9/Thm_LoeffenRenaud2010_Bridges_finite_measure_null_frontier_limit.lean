-- Prove2me | Theorems.hex_d1.hex_f9.Thm_LoeffenRenaud2010_Bridges_finite_measure_null_frontier_limit
-- name    : LoeffenRenaud2010.Bridges.finite_measure_null_frontier_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:55:27.939071+00:00
-- url     : https://prove2.me/theorems/d1f9733f-c10c-5cfd-b956-c82cdfe2d25f
-- title:
--   Weak limits give finite-measure convergence on sets with negligible frontier
-- statement:
--   Normalize to probabilities, apply Portmanteau and recover the original masses.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_measure_null_frontier_limit {Ω : Type*} [Nonempty Ω] [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    (μs : ℕ → FiniteMeasure Ω) (μ : FiniteMeasure Ω)
    (hμ : μ ≠ 0) (hT : Tendsto μs atTop (𝓝 μ))
    (E : Set Ω) (hE : (μ : Measure Ω) (frontier E) = 0) :
    Tendsto (fun n => (μs n : Measure Ω).real E) atTop (𝓝 ((μ : Measure Ω).real E)) := by
  sorry
