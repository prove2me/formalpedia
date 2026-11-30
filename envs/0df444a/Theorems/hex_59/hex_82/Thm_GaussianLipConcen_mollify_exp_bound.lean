-- Prove2me | Theorems.hex_59.hex_82.Thm_GaussianLipConcen_mollify_exp_bound
-- name    : GaussianLipConcen.mollify_exp_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:16.117148+00:00
-- url     : https://prove2.me/theorems/5982e9e5-c744-559f-8e67-503e22621638
-- title:
--   Gaussian Lip Concen: mollify exp bound
-- statement:
--   |t * f_ε(x)| ≤ |t| * (|f 0| + L√n + L‖x‖).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L946-L951
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L946-L951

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

theorem GaussianLipConcen.mollify_exp_bound {f : 𝔼 → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : LipschitzWith L f) (t : ℝ) (x : 𝔼) :
    |t * mollify ε f x| ≤ |t| * (|f 0| + L * Real.sqrt n + L * ‖x‖) := by sorry
