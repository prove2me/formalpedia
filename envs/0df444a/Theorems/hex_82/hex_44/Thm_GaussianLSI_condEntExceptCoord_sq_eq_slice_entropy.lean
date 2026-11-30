-- Prove2me | Theorems.hex_82.hex_44.Thm_GaussianLSI_condEntExceptCoord_sq_eq_slice_entropy
-- name    : GaussianLSI.condEntExceptCoord_sq_eq_slice_entropy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:04.862387+00:00
-- url     : https://prove2.me/theorems/8244eb47-89e7-5aef-9e48-90d8c1d5936c
-- title:
--   Gaussian LSI: cond Ent Except Coord sq eq slice entropy
-- statement:
--   The Gaussian LSI construction uses the cond Ent Except Coord sq eq slice entropy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L134-L139
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L134-L139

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

theorem GaussianLSI.condEntExceptCoord_sq_eq_slice_entropy {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    SubAddEnt.condEntExceptCoord (μs := fun _ : Fin n => gaussianReal 0 1) i
      (fun z => (g z)^2) x =
      LogSobolev.entropy (gaussianReal 0 1) (fun y => (sliceFunction i g x y)^2) := by sorry
