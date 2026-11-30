-- Prove2me | Theorems.hex_67.hex_67.Thm_GaussianLipConcen_lipschitzE_integrable
-- name    : GaussianLipConcen.lipschitzE_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:00.689809+00:00
-- url     : https://prove2.me/theorems/6767e519-7dc7-5896-acae-76fae56ace41
-- title:
--   Gaussian Lip Concen: lipschitz E integrable
-- statement:
--   Lipschitz functions on EuclideanSpace are integrable under the Gaussian measure.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L769-L806
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L769-L806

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

theorem GaussianLipConcen.lipschitzE_integrable {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f) :
    Integrable f (stdGaussianE n) := by sorry
