-- Prove2me | Theorems.hex_a9.hex_86.Thm_RMT_matrixSingularValue_bounds_of_sampleCovarianceDeviationOperatorNorm_le_max
-- name    : RMT.matrixSingularValue_bounds_of_sampleCovarianceDeviationOperatorNorm_le_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:18.103912+00:00
-- url     : https://prove2.me/theorems/a9860fa6-f6bf-5b4a-bf7a-dd47742d3319
-- title:
--   RMT: matrix Singular Value bounds of sample Covariance Deviation Operator Norm le max
-- statement:
--   The RMT construction uses the matrix Singular Value bounds of sample Covariance Deviation Operator Norm le max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L322-L408
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L322-L408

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
omit [MeasurableSpace Ω]

theorem RMT.matrixSingularValue_bounds_of_sampleCovarianceDeviationOperatorNorm_le_max
    {m n k : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hdev : sampleCovarianceDeviationOperatorNorm A ≤
      max (B / √(m : ℝ)) ((B / √(m : ℝ)) ^ 2))
    (hk : k < n) :
    √(m : ℝ) - B ≤ matrixSingularValue A k ∧
      matrixSingularValue A k ≤ √(m : ℝ) + B := by sorry
