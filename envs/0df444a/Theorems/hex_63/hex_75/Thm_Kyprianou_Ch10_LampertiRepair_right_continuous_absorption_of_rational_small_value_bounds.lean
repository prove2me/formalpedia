-- Prove2me | Theorems.hex_63.hex_75.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_absorption_of_rational_small_value_bounds
-- name    : Kyprianou.Ch10.LampertiRepair.right_continuous_absorption_of_rational_small_value_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:35:54.857864+00:00
-- url     : https://prove2.me/theorems/6375b1eb-f0e0-5d0f-a642-d47edf7b0f5d
-- title:
--   Bounds on rational observations imply absorption for a right-continuous process
-- statement:
--   For each rational terminal time, use the weighted null event of earlier arbitrarily small observations. Right continuity then rules out departure from zero at any real time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.right_continuous_absorption_of_rational_small_value_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : ℝ≥0 → Ω → ℝ≥0∞) (hV : ∀ t, Measurable (V t))
    (hRC : ∀ᵐ w ∂P, ∀ t, Tendsto (fun u => V u w) (𝓝[Set.Ici t] t) (𝓝 (V t w)))
    (eps : ℚ → ℕ → ℝ≥0∞) (hE : ∀ q n, 0 < eps q n)
    (K : ℚ → ℕ → ℝ≥0∞) (hK : ∀ q, Tendsto (K q) atTop (𝓝 0))
    (F : ℚ → Ω → ℝ≥0∞) (hF : ∀ q, Measurable (F q))
    (hFpos : ∀ (q : ℚ) w, 0 < V (Real.toNNReal (q : ℝ)) w → 0 < F q w)
    (hBound : ∀ (q : ℚ) n,
      (P.withDensity (F q))
        (⋃ r : ℚ, {w | Real.toNNReal (r : ℝ) < Real.toNNReal (q : ℝ) ∧
          V (Real.toNNReal (r : ℝ)) w < eps q n}) ≤ K q n) :
    ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t → V s w = 0 → V t w = 0 := by sorry
