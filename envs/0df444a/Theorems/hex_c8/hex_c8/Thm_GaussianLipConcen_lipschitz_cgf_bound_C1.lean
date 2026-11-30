-- Prove2me | Theorems.hex_c8.hex_c8.Thm_GaussianLipConcen_lipschitz_cgf_bound_C1
-- name    : GaussianLipConcen.lipschitz_cgf_bound_C1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:22.456815+00:00
-- url     : https://prove2.me/theorems/c8c8e04c-f162-5b6c-b152-cbf91638b608
-- title:
--   Gaussian Lip Concen: lipschitz cgf bound C1
-- statement:
--   CGF bound for C¹ Lipschitz on EuclideanSpace: cgf ≤ t²L²/2.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1146-L1199
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1146-L1199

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

theorem GaussianLipConcen.lipschitz_cgf_bound_C1 {f : 𝔼 → ℝ} {L : ℝ}
    (hn : 0 < n) (hL : 0 < L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f)
    (hf_C1 : ContDiff ℝ 1 f) (t : ℝ) :
    let μ := stdGaussianE n
    cgf (fun x => f x - ∫ y, f y ∂μ) μ t ≤ t^2 * L^2 / 2 := by sorry
