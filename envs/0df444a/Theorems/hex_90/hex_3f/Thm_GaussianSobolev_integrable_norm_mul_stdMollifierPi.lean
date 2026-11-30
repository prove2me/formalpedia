-- Prove2me | Theorems.hex_90.hex_3f.Thm_GaussianSobolev_integrable_norm_mul_stdMollifierPi
-- name    : GaussianSobolev.integrable_norm_mul_stdMollifierPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:21.146926+00:00
-- url     : https://prove2.me/theorems/903f67f1-09a8-52c6-a702-148cc42efa7a
-- title:
--   Gaussian Sobolev: integrable norm mul std Mollifier Pi
-- statement:
--   Integrability of ‖z‖ * ρ_ε(z) (the mollifier has compact support).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L141-L149
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L141-L149

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.integrable_norm_mul_stdMollifierPi {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z : E n => ‖z‖ * stdMollifierPi n ε z) volume := by sorry
