-- Prove2me | Theorems.hex_c5.hex_8b.Thm_LoeffenRenaud2010_Bridges_compensated_shifted_levy_kernel_limit
-- name    : LoeffenRenaud2010.Bridges.compensated_shifted_levy_kernel_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:50:56.670483+00:00
-- url     : https://prove2.me/theorems/c58b8460-c5a0-51f0-ba6b-611d272ddd3f
-- title:
--   Compensated shifted jump kernels converge in their Laplace integrals
-- statement:
--   Retain the compensation cutoff in the original coordinates and apply dominated convergence with the quadratic small-jump bound.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.compensated_shifted_levy_kernel_limit (ν : Measure ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    let z := fun n (y : ℝ) => min (y+δ n) 0
    Tendsto (fun n => ∫ y in Iio (0 : ℝ), Real.exp (θ*z n y)-1 -
          θ*z n y*((Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ)) y) ∂ν)
      atTop (𝓝 (∫ y in Iio (0 : ℝ), Real.exp (θ*y)-1 -
          θ*y*((Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ)) y) ∂ν)) := by
  sorry
