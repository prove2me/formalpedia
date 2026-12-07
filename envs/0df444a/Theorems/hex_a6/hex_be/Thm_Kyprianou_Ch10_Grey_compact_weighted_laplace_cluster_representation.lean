-- Prove2me | Theorems.hex_a6.hex_be.Thm_Kyprianou_Ch10_Grey_compact_weighted_laplace_cluster_representation
-- name    : Kyprianou.Ch10.Grey.compact_weighted_laplace_cluster_representation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:37:33.731086+00:00
-- url     : https://prove2.me/theorems/a6be5f77-91d3-571f-853f-bce4c80a5b20
-- title:
--   A compact weighted measure represents the limiting compensated Laplace generator
-- statement:
--   Bound the measure masses through the convergent transform second differences, then use one compact cluster measure for all continuous compensated tests.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.compact_weighted_laplace_cluster_representation
    (μ : ℕ → Measure Mass) [∀ n, IsFiniteMeasure (μ n)]
    (c : ℕ → Mass) (hc : ∀ n, c n ≠ ⊤) (d : ℕ → ℝ)
    (ψ : Time → ℝ)
    (hA : ∀ q : Time, Tendsto (fun n => d n * (q:ℝ) +
      (c n).toReal * ((∫ z, (expNegMass q z).toReal ∂μ n) - 1)) atTop (𝓝 (ψ q))) :
    ∃ M : FiniteMeasure Mass, ∀ q : Time, 0 < q →
      (∫ z, (if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
        (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2) ∂(M : Measure Mass)) =
        ψ q - ψ 0 + (q:ℝ)*(ψ 0 - ψ 1) := by sorry
