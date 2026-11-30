-- Prove2me | Theorems.hex_bc.hex_39.Thm_GaussianSobolevReal_hasCompactSupport_sq
-- name    : GaussianSobolevReal.hasCompactSupport_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:03.056282+00:00
-- url     : https://prove2.me/theorems/bc39b717-0000-5102-a9a3-47dc051ff649
-- title:
--   Gaussian Sobolev Real: has Compact Support sq
-- statement:
--   Square of compactly supported function has compact support.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L353-L366
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L353-L366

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

theorem GaussianSobolevReal.hasCompactSupport_sq {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => (g x)^2) := by sorry
