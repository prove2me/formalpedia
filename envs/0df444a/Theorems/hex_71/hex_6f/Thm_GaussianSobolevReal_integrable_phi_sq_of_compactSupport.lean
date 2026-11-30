-- Prove2me | Theorems.hex_71.hex_6f.Thm_GaussianSobolevReal_integrable_phi_sq_of_compactSupport
-- name    : GaussianSobolevReal.integrable_phi_sq_of_compactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:00.505033+00:00
-- url     : https://prove2.me/theorems/716fd7cc-da41-5e47-a1ca-c90defa1b069
-- title:
--   Gaussian Sobolev Real: integrable phi sq of compact Support
-- statement:
--   φ(g²) is integrable for compactly supported continuous g.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L386-L396
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L386-L396

import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
set_option autoImplicit false
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
open GaussianSobolevReal
open LogSobolev
noncomputable section
variable {μ : Measure ℝ}

theorem GaussianSobolevReal.integrable_phi_sq_of_compactSupport {g : ℝ → ℝ} (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ]
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun x => phi ((g x)^2)) μ := by sorry
