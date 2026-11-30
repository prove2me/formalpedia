-- Prove2me | Theorems.hex_bc.hex_1b.Thm_GaussianLSI_gaussian_logSobolev_CompSmo_fderiv
-- name    : GaussianLSI.gaussian_logSobolev_CompSmo_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:32.73585+00:00
-- url     : https://prove2.me/theorems/bc1b1345-78fd-51d7-9012-1ab7045395ef
-- title:
--   Gaussian LSI: gaussian log Sobolev Comp Smo fderiv
-- statement:
--   The Gaussian LSI construction uses the gaussian log Sobolev Comp Smo fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSICompSmo.lean#L94-L97
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSICompSmo.lean#L94-L97

import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology
open scoped ENNReal Topology
open EfronSteinApp GaussianPoincare BernoulliLSI
open GaussianLSI

theorem GaussianLSI.gaussian_logSobolev_CompSmo_fderiv {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    LogSobolev.entropy stdGaussianMeasure (fun x => (f x)^2) ≤
    2 * ∫ x, ‖fderiv ℝ f x‖^2 ∂stdGaussianMeasure := by sorry
