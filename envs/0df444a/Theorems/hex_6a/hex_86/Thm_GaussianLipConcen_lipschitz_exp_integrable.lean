-- Prove2me | Theorems.hex_6a.hex_86.Thm_GaussianLipConcen_lipschitz_exp_integrable
-- name    : GaussianLipConcen.lipschitz_exp_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:36.038993+00:00
-- url     : https://prove2.me/theorems/6a86c71c-17d9-5203-9b84-77f77376936f
-- title:
--   Gaussian Lip Concen: lipschitz exp integrable
-- statement:
--   exp(t(f-Ef)) is integrable for Lipschitz f under Gaussian.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L161-L241
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L161-L241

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

theorem GaussianLipConcen.lipschitz_exp_integrable {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f)
    (t : ℝ) :
    Integrable (fun x => exp (t * (f x - ∫ y, f y ∂(stdGaussianPi n))))
        (stdGaussianPi n) := by sorry
