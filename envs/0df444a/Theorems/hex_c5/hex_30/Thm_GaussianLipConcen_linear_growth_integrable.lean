-- Prove2me | Theorems.hex_c5.hex_30.Thm_GaussianLipConcen_linear_growth_integrable
-- name    : GaussianLipConcen.linear_growth_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:11.324898+00:00
-- url     : https://prove2.me/theorems/c5303e20-46d5-5202-82bd-08b208fb7a8b
-- title:
--   Gaussian Lip Concen: linear growth integrable
-- statement:
--   |f 0| + L√n + L‖x‖ is integrable under Gaussian.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L912-L924
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L912-L924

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

theorem GaussianLipConcen.linear_growth_integrable {f : 𝔼 → ℝ} {L : ℝ≥0} :
    Integrable (fun x : 𝔼 => |f 0| + L * Real.sqrt n + L * ‖x‖)
      (stdGaussianE n) := by sorry
