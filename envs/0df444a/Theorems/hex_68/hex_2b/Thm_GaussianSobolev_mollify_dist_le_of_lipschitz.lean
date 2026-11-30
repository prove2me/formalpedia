-- Prove2me | Theorems.hex_68.hex_2b.Thm_GaussianSobolev_mollify_dist_le_of_lipschitz
-- name    : GaussianSobolev.mollify_dist_le_of_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:14.819495+00:00
-- url     : https://prove2.me/theorems/682b910a-2950-5887-9e89-adc24aaf06e7
-- title:
--   Gaussian Sobolev: mollify dist le of lipschitz
-- statement:
--   Quantitative mollification approximation error for Lipschitz functions.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L152-L191
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L152-L191

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.mollify_dist_le_of_lipschitz {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hf : LipschitzWith L f) (x : E n) :
    dist (mollify ε f x) (f x) ≤ L * ∫ z : E n, ‖z‖ * stdMollifierPi n ε z := by sorry
