-- Prove2me | Theorems.hex_8b.hex_9c.Thm_GaussianSobolev_fderiv_zero_at_ball_boundary
-- name    : GaussianSobolev.fderiv_zero_at_ball_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:30.711674+00:00
-- url     : https://prove2.me/theorems/8b9c2c95-2021-5798-93b4-912a5997eff1
-- title:
--   Gaussian Sobolev: fderiv zero at ball boundary
-- statement:
--   At a point x on the sphere ‖x‖ = R, if f·g is differentiable and g = 0 on the closed ball,
--       then fderiv ℝ (f * g) x = 0.
--
--       The key insight is that the function is identically 0 on the closed ball {y : ‖y‖ ≤ R},
--       and x is on the boundary. For any direction pointing "inward" (toward the ball's interior),
--       the function values are all 0, so the directional derivative is 0. Since these directions
--       span the space, the full fderiv must be 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L695-L806
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L695-L806

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.fderiv_zero_at_ball_boundary {R : ℝ} {f g : E n → ℝ} {x : E n}
    (hR : 0 < R) (hnorm_eq : ‖x‖ = R) (hx_ne : x ≠ 0)
    (h_zero_ball : ∀ y, ‖y‖ ≤ R → (f * g) y = 0)
    (hdiff_prod : DifferentiableAt ℝ (f * g) x) :
    fderiv ℝ (f * g) x = 0 := by sorry
