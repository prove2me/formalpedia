-- Prove2me | Theorems.hex_78.hex_a1.Thm_GaussianSobolevReal_phi_continuous
-- name    : GaussianSobolevReal.phi_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:53.851568+00:00
-- url     : https://prove2.me/theorems/78a17d20-ea16-5c3a-80fd-1e8c6b765376
-- title:
--   Gaussian Sobolev Real: phi continuous
-- statement:
--   The entropy density φ(t) = t log t is continuous.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L58-L60
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L58-L60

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

theorem GaussianSobolevReal.phi_continuous : Continuous phi := by sorry
