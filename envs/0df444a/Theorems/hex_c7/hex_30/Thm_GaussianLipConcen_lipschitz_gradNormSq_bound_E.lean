-- Prove2me | Theorems.hex_c7.hex_30.Thm_GaussianLipConcen_lipschitz_gradNormSq_bound_E
-- name    : GaussianLipConcen.lipschitz_gradNormSq_bound_E
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:02.326224+00:00
-- url     : https://prove2.me/theorems/c73076a4-ab34-586b-aa2d-0a67a7657673
-- title:
--   Gaussian Lip Concen: lipschitz grad Norm Sq bound E
-- statement:
--   For L-Lipschitz f on EuclideanSpace, |∇(f ∘ e.symm)|² ≤ L².
--   This is needed for the mollification argument.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L810-L859
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L810-L859

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}

theorem GaussianLipConcen.lipschitz_gradNormSq_bound_E {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f)
    (hf_C1 : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin n)) :
    GaussianLSI.gradNormSq n (f ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)
      ((EuclideanSpace.equiv (Fin n) ℝ) x) ≤ L^2 := by sorry
