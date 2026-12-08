-- Prove2me | Theorems.hex_80.hex_f4.Thm_LoeffenRenaud2010_Bridges_convex_derivative_family_uniform_local_lip
-- name    : LoeffenRenaud2010.Bridges.convex_derivative_family_uniform_local_lip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:55:47.857127+00:00
-- url     : https://prove2.me/theorems/80f4aa7e-1480-5fd2-805b-59ee8d16eaa5
-- title:
--   Convex approximating slopes have uniform local Lipschitz bounds
-- statement:
--   The integral of each slope is an increment of the original function, giving uniform interior bounds and then uniform local Lipschitz constants.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter Metric
open scoped NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.convex_derivative_family_uniform_local_lip (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ)
    (hF : ∀ x > 0, Tendsto (fun n => F n x) atTop (𝓝 (W x)))
    (hreg : ∀ n, ContDiffOn ℝ 1 (F n) (Ioi 0))
    (hconv : ∀ n, ConvexOn ℝ (Ioi 0) (deriv (F n)))
    (hpos : ∀ n x, 0 < x → 0 ≤ deriv (F n) x) :
    ∀ x > 0, ∃ d : ℝ, 0 < d ∧ d < x ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ n y z, y ∈ Icc (x-d) (x+d) → z ∈ Icc (x-d) (x+d) →
        |deriv (F n) y-deriv (F n) z| ≤ M*|y-z| := by
  sorry
