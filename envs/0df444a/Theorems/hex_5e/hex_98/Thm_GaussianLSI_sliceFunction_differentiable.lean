-- Prove2me | Theorems.hex_5e.hex_98.Thm_GaussianLSI_sliceFunction_differentiable
-- name    : GaussianLSI.sliceFunction_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:46.316141+00:00
-- url     : https://prove2.me/theorems/5e983de9-f4d7-5786-a5f0-61f332cf274c
-- title:
--   Gaussian LSI: slice Function differentiable
-- statement:
--   Slices of differentiable functions are differentiable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L64-L70
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L64-L70

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators ENNReal
open GaussianLSI

theorem GaussianLSI.sliceFunction_differentiable {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg_diff : Differentiable ℝ g) (x : Fin n → ℝ) :
    Differentiable ℝ (sliceFunction i g x) := by sorry
