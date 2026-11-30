-- Prove2me | Theorems.hex_cb.hex_73.Thm_GaussianSobolev_cutoff_product_rule
-- name    : GaussianSobolev.cutoff_product_rule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:58.455272+00:00
-- url     : https://prove2.me/theorems/cb73cd94-2ebd-510c-939c-088750efa5c3
-- title:
--   Gaussian Sobolev: cutoff product rule
-- statement:
--   The product rule for the gradient of f·χ_R at a point.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L331-L337
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L331-L337

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.cutoff_product_rule (f : E n → ℝ) (hf : Differentiable ℝ f) (R : ℝ) (hR : 0 < R) (x : E n) :
    fderiv ℝ (f * smoothCutoffR R) x =
      f x • fderiv ℝ (smoothCutoffR R) x + smoothCutoffR R x • fderiv ℝ f x := by sorry
