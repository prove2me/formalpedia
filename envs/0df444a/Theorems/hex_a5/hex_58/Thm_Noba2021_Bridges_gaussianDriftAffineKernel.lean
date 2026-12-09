-- Prove2me | Theorems.hex_a5.hex_58.Thm_Noba2021_Bridges_gaussianDriftAffineKernel
-- name    : Noba2021.Bridges.gaussianDriftAffineKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:15:00.803605+00:00
-- url     : https://prove2.me/theorems/a55850dd-3d56-5ae9-85b8-b1541a1c3c4f
-- title:
--   Gaussian drift kernel as a centered square-root-time increment
-- statement:
--   The affine Gaussian law and its first three integrable moments permit a uniform Taylor estimate for the actual drift-plus-Brownian factor.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.gaussianDriftAffineKernel (v : ℝ≥0) (b : ℝ) (t : ℝ≥0) :
    let N := gaussianReal 0 v
    Integrable (fun z : ℝ => z) N ∧ Integrable (fun z : ℝ => z^2) N ∧
    Integrable (fun z : ℝ => |z|^3) N ∧
    (∫ z, z ∂N)=0 ∧ (∫ z, z^2 ∂N)=(v:ℝ) ∧
    N.map (fun z => b*(t:ℝ)+Real.sqrt (t:ℝ)*z) =
      gaussianReal (b*(t:ℝ)) (t*v) := by sorry
