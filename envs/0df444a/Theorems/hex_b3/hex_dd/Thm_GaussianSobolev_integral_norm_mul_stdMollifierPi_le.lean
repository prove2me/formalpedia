-- Prove2me | Theorems.hex_b3.hex_dd.Thm_GaussianSobolev_integral_norm_mul_stdMollifierPi_le
-- name    : GaussianSobolev.integral_norm_mul_stdMollifierPi_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:12.194725+00:00
-- url     : https://prove2.me/theorems/b3dd1bfc-412b-53e0-b38a-f2a85a05035b
-- title:
--   Gaussian Sobolev: integral norm mul std Mollifier Pi le
-- statement:
--   The first moment integral ∫ ‖z‖ * ρ_ε(z) dz is bounded by ε * √n.
--
--   On the support of ρ_ε (contained in closedBall 0 (ε√n)), we have ‖z‖ ≤ ε√n.
--   Since ∫ ρ_ε = 1, we get ∫ ‖z‖ * ρ_ε ≤ ε√n.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L199-L221
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L199-L221

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.integral_norm_mul_stdMollifierPi_le {ε : ℝ} (hε : 0 < ε) :
    ∫ z : E n, ‖z‖ * stdMollifierPi n ε z ≤ ε * Real.sqrt n := by sorry
