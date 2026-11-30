-- Prove2me | Theorems.hex_d9.hex_27.Thm_GaussianLipConcen_cgf_mollify_tendsto_of_lipschitz
-- name    : GaussianLipConcen.cgf_mollify_tendsto_of_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:21.797505+00:00
-- url     : https://prove2.me/theorems/d9276c57-2bef-5978-96dc-1c86d97146b9
-- title:
--   Gaussian Lip Concen: cgf mollify tendsto of lipschitz
-- statement:
--   cgf(f_ε - E[f_ε], t) → cgf(f - E[f], t) as ε → 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1092-L1141
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1092-L1141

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

theorem GaussianLipConcen.cgf_mollify_tendsto_of_lipschitz {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ) :
    Tendsto (fun ε => cgf (fun x => mollify ε f x -
        ∫ y, mollify ε f y ∂(stdGaussianE n))
        (stdGaussianE n) t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (cgf (fun x => f x - ∫ y, f y ∂(stdGaussianE n))
        (stdGaussianE n) t)) := by sorry
