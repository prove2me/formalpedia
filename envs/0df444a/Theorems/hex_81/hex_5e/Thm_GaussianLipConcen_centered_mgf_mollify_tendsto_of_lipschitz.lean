-- Prove2me | Theorems.hex_81.hex_5e.Thm_GaussianLipConcen_centered_mgf_mollify_tendsto_of_lipschitz
-- name    : GaussianLipConcen.centered_mgf_mollify_tendsto_of_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:19.577794+00:00
-- url     : https://prove2.me/theorems/815e5317-f2c9-5858-b790-cb1fc243a743
-- title:
--   Gaussian Lip Concen: centered mgf mollify tendsto of lipschitz
-- statement:
--   E[exp(t*(f_ε - E[f_ε]))] → E[exp(t*(f - E[f]))] as ε → 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1057-L1089
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1057-L1089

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

theorem GaussianLipConcen.centered_mgf_mollify_tendsto_of_lipschitz {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ) :
    Tendsto (fun ε => ∫ x, exp (t * (mollify ε f x - ∫ y, mollify ε f y ∂(stdGaussianE n)))
        ∂(stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, exp (t * (f x - ∫ y, f y ∂(stdGaussianE n)))
        ∂(stdGaussianE n))) := by sorry
