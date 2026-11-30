-- Prove2me | Theorems.hex_8e.hex_fa.Thm_GaussianSobolev_mollify_lipschitzWith
-- name    : GaussianSobolev.mollify_lipschitzWith
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:21.14417+00:00
-- url     : https://prove2.me/theorems/8efa689e-5875-530d-8f85-d70852e8db29
-- title:
--   Gaussian Sobolev: mollify lipschitz With
-- statement:
--   Mollification preserves Lipschitz constant.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L61-L104
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L61-L104

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.mollify_lipschitzWith {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hf : LipschitzWith L f) : LipschitzWith L (mollify ε f) := by sorry
