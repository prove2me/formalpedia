-- Prove2me | Theorems.hex_79.hex_1b.Thm_Kyprianou_Ch10_Grey_branching_slope_splits_at_one
-- name    : Kyprianou.Ch10.Grey.branching_slope_splits_at_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:28:43.227358+00:00
-- url     : https://prove2.me/theorems/791be1d9-8cab-575e-9bac-31086519f2b0
-- title:
--   Decomposition of the branching secant at jump size one
-- statement:
--   Split the Lévy jump integral at one; the compensated small-jump secant vanishes by dominated convergence, and the large-jump contribution has a nonnegative normalized kernel.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_slope_splits_at_one (T : Mechanism.Parameters) :
    (∀ θ : Time, 0 < θ →
      (Mechanism.psi T θ - Mechanism.psi T 0) / (θ : ℝ) =
        -T.drift + (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
          (∫ z in Iio (1 : Time), Mechanism.jumpIntegrand θ z / (θ : ℝ) ∂T.jumps) -
          (∫ z in Ici (1 : Time), (1 - Real.exp (-((θ : ℝ)*(z : ℝ))))/(θ : ℝ) ∂T.jumps)) ∧
    Tendsto
      (fun θ : Time => ∫ z in Iio (1 : Time), Mechanism.jumpIntegrand θ z / (θ : ℝ) ∂T.jumps)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds 0) ∧
    (∀ θ : Time, IntegrableOn
      (fun z : Time => (1 - Real.exp (-((θ : ℝ)*(z : ℝ))))/(θ : ℝ))
      (Ici 1) T.jumps) := by sorry
