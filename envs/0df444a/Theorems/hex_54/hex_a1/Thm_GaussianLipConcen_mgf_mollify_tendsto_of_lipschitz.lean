-- Prove2me | Theorems.hex_54.hex_a1.Thm_GaussianLipConcen_mgf_mollify_tendsto_of_lipschitz
-- name    : GaussianLipConcen.mgf_mollify_tendsto_of_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:19.04004+00:00
-- url     : https://prove2.me/theorems/54a18d12-1468-523f-93cc-afd8bc7cd59e
-- title:
--   Gaussian Lip Concen: mgf mollify tendsto of lipschitz
-- statement:
--   E[exp(t*f_ε(X))] → E[exp(t*f(X))] via dominated convergence.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1036-L1054
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1036-L1054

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

theorem GaussianLipConcen.mgf_mollify_tendsto_of_lipschitz {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ) :
    Tendsto (fun ε => ∫ x, exp (t * mollify ε f x) ∂(stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, exp (t * f x) ∂(stdGaussianE n))) := by sorry
