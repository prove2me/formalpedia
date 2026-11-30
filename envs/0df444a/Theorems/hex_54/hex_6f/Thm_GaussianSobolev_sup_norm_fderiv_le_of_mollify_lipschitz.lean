-- Prove2me | Theorems.hex_54.hex_6f.Thm_GaussianSobolev_sup_norm_fderiv_le_of_mollify_lipschitz
-- name    : GaussianSobolev.sup_norm_fderiv_le_of_mollify_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:53:00.566592+00:00
-- url     : https://prove2.me/theorems/546fefea-fde6-58cd-8021-4c0092bb45e8
-- title:
--   Gaussian Sobolev: sup norm fderiv le of mollify lipschitz
-- statement:
--   Gradient of mollified Lipschitz function is uniformly bounded by the Lipschitz constant.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L118-L124
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L118-L124

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.sup_norm_fderiv_le_of_mollify_lipschitz {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hf : LipschitzWith L f) (x : E n) :
    ‖fderiv ℝ (mollify ε f) x‖ ≤ L := by sorry
