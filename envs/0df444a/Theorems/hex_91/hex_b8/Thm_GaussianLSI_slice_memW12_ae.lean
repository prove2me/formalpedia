-- Prove2me | Theorems.hex_91.hex_b8.Thm_GaussianLSI_slice_memW12_ae
-- name    : GaussianLSI.slice_memW12_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:04.824143+00:00
-- url     : https://prove2.me/theorems/91b8dea6-8115-5a81-a384-3caede534582
-- title:
--   Gaussian LSI: slice mem W12 ae
-- statement:
--   Slices of W^{1,2} functions are a.e. in the one-dimensional Gaussian Sobolev space.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L142-L194
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L142-L194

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

theorem GaussianLSI.slice_memW12_ae {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg : MemW12GaussianPi n g (GaussianMeasure.stdGaussianPi n))
    (hg_diff : Differentiable ℝ g) :
    ∀ᵐ x ∂(GaussianMeasure.stdGaussianPi n),
      GaussianSobolevReal.MemW12GaussianReal (sliceFunction i g x) (gaussianReal 0 1) := by sorry
