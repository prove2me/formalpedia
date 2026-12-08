-- Prove2me | Theorems.hex_91.hex_ca.Thm_LoeffenRenaud2010_Bridges_compensated_exponential_gaussian_laplace
-- name    : LoeffenRenaud2010.Bridges.compensated_exponential_gaussian_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:44:54.827593+00:00
-- url     : https://prove2.me/theorems/91ca9ef3-67d8-5bea-aed3-dfef851da2ee
-- title:
--   Finite exponential jumps approximate the Gaussian Laplace term
-- statement:
--   Compute the compensated exponential-jump transform at each rate; its quadratic term tends to the Gaussian contribution.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.compensated_exponential_gaussian_laplace (σ θ : ℝ) (hθ : 0 ≤ θ) :
    (∀ n : ℝ, 0 < n →
      (σ^2*n^3/2)*(∫ y in Ioi (0 : ℝ),
        Real.exp (-n*y)*(Real.exp (-θ*y)-1+θ*y)) =
        (σ^2*θ^2/2)*(n/(n+θ))) ∧
    Tendsto (fun n : ℝ => (σ^2*n^3/2)*(∫ y in Ioi (0 : ℝ),
      Real.exp (-n*y)*(Real.exp (-θ*y)-1+θ*y))) atTop (𝓝 (σ^2*θ^2/2)) := by
  sorry
