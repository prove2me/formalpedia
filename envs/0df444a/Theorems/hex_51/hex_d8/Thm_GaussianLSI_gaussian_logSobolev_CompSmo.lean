-- Prove2me | Theorems.hex_51.hex_d8.Thm_GaussianLSI_gaussian_logSobolev_CompSmo
-- name    : GaussianLSI.gaussian_logSobolev_CompSmo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:31.55792+00:00
-- url     : https://prove2.me/theorems/51d8324e-74da-51bf-be18-9c94f1a1121a
-- title:
--   Gaussian LSI: gaussian log Sobolev Comp Smo
-- statement:
--   **1-Dimensional Gaussian Log-Sobolev Inequality for Compactly Supported Smooth Functions**
--
--   For f ∈ C_c²(ℝ) (compactly supported, twice continuously differentiable), the entropy
--   of f² under the standard Gaussian measure is bounded by twice the expected squared derivative:
--
--     Ent_{N(0,1)}(f²) ≤ 2 · E[f'(X)²]
--
--   where Ent_μ(g) = ∫ g log g dμ - (∫ g dμ) log(∫ g dμ).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSICompSmo.lean#L50-L82
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSICompSmo.lean#L50-L82

import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology
open scoped ENNReal Topology
open EfronSteinApp GaussianPoincare BernoulliLSI
open GaussianLSI

theorem GaussianLSI.gaussian_logSobolev_CompSmo {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    LogSobolev.entropy stdGaussianMeasure (fun x => (f x)^2) ≤
    2 * ∫ x, (deriv f x)^2 ∂stdGaussianMeasure := by sorry
