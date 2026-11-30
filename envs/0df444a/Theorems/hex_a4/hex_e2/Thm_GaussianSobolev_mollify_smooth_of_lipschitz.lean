-- Prove2me | Theorems.hex_a4.hex_e2.Thm_GaussianSobolev_mollify_smooth_of_lipschitz
-- name    : GaussianSobolev.mollify_smooth_of_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:03.904845+00:00
-- url     : https://prove2.me/theorems/a4e2e0b1-1d72-54a0-92ef-40072a962a44
-- title:
--   Gaussian Sobolev: mollify smooth of lipschitz
-- statement:
--   Mollification of a Lipschitz function is smooth (C^∞).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L107-L115
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L107-L115

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.mollify_smooth_of_lipschitz {f : E n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε f) := by sorry
