-- Prove2me | Theorems.hex_c3.hex_fc.Thm_RMT_subGaussianVectorPsi2Norm_le_maxMatrixRowSubGaussianPsi2Norm
-- name    : RMT.subGaussianVectorPsi2Norm_le_maxMatrixRowSubGaussianPsi2Norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:20.47888+00:00
-- url     : https://prove2.me/theorems/c3fc44bb-6113-52a1-aa23-993e869b5ed2
-- title:
--   RMT: sub Gaussian Vector Psi2 Norm le max Matrix Row Sub Gaussian Psi2 Norm
-- statement:
--   The RMT construction uses the sub Gaussian Vector Psi2 Norm le max Matrix Row Sub Gaussian Psi2 Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1427-L1436
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1427-L1436

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]

theorem RMT.subGaussianVectorPsi2Norm_le_maxMatrixRowSubGaussianPsi2Norm {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) (i : Fin m) :
    subGaussianVectorPsi2Norm (randomMatrixRowVector A i) μ ≤
      maxMatrixRowSubGaussianPsi2Norm A μ := by sorry
