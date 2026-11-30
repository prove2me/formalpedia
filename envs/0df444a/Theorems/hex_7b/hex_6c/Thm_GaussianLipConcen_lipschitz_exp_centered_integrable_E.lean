-- Prove2me | Theorems.hex_7b.hex_6c.Thm_GaussianLipConcen_lipschitz_exp_centered_integrable_E
-- name    : GaussianLipConcen.lipschitz_exp_centered_integrable_E
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:27.770465+00:00
-- url     : https://prove2.me/theorems/7b6cfd5e-e345-524f-91e2-8b06c279a828
-- title:
--   Gaussian Lip Concen: lipschitz exp centered integrable E
-- statement:
--   exp(t*(f-E[f])) is integrable for Lipschitz f.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1222-L1276
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1222-L1276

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
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GaussianLipConcen.lipschitz_exp_centered_integrable_E {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ) :
    let μ := stdGaussianE n
    Integrable (fun x => exp (t * (f x - ∫ y, f y ∂μ))) μ := by sorry
