-- Prove2me | Theorems.hex_88.hex_7b.Thm_GaussianLipConcen_integral_mollify_tendsto_of_lipschitz
-- name    : GaussianLipConcen.integral_mollify_tendsto_of_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:12.973773+00:00
-- url     : https://prove2.me/theorems/887b9989-f745-501e-84b1-a23e87e1ad64
-- title:
--   Gaussian Lip Concen: integral mollify tendsto of lipschitz
-- statement:
--   E[f_ε(X)] → E[f(X)] via dominated convergence.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L927-L943
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L927-L943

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

theorem GaussianLipConcen.integral_mollify_tendsto_of_lipschitz {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    Tendsto (fun ε => ∫ x, mollify ε f x ∂(stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, f x ∂(stdGaussianE n))) := by sorry
