-- Prove2me | Theorems.hex_60.hex_b2.Thm_GaussianSobolev_mollify_const_integrable
-- name    : GaussianSobolev.mollify_const_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:12.236099+00:00
-- url     : https://prove2.me/theorems/60b2d956-6dde-5db8-b04d-708ee93a9cbb
-- title:
--   Gaussian Sobolev: mollify const integrable
-- statement:
--   Helper: constant * ρ_ε is integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L53-L56
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L53-L56

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.mollify_const_integrable {c : ℝ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : E n => c * stdMollifierPi n ε y) volume := by sorry
