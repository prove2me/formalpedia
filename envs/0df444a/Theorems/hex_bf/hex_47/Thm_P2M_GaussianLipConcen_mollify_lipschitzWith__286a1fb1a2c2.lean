-- Prove2me | Theorems.hex_bf.hex_47.Thm_P2M_GaussianLipConcen_mollify_lipschitzWith__286a1fb1a2c2
-- name    : P2M_GaussianLipConcen_mollify_lipschitzWith__286a1fb1a2c2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:05.393941+00:00
-- url     : https://prove2.me/theorems/bf4752b7-2b8b-5bec-9986-6f02ec282897
-- title:
--   P2 M Gaussian Lip Concen mollify lipschitz With  286a1fb1a2c2: P2 M Gaussian Lip Concen mollify lipschitz With  286a1fb1a2c2
-- statement:
--   Mollified Lipschitz functions are Lipschitz with the same constant.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L878-L880
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L878-L880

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

theorem P2M_GaussianLipConcen_mollify_lipschitzWith__286a1fb1a2c2 {f : 𝔼 → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hf : LipschitzWith L f) : LipschitzWith L (mollify ε f) := by sorry

alias «GaussianLipConcen».«mollify_lipschitzWith'» := P2M_GaussianLipConcen_mollify_lipschitzWith__286a1fb1a2c2
