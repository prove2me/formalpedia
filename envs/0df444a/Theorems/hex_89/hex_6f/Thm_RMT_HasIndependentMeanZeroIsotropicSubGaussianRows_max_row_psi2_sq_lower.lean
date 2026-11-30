-- Prove2me | Theorems.hex_89.hex_6f.Thm_RMT_HasIndependentMeanZeroIsotropicSubGaussianRows_max_row_psi2_sq_lower
-- name    : RMT.HasIndependentMeanZeroIsotropicSubGaussianRows.max_row_psi2_sq_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:44.650872+00:00
-- url     : https://prove2.me/theorems/896f72ef-f4ff-5eec-aaf8-b6183a3c622b
-- title:
--   Has Independent Mean Zero Isotropic Sub Gaussian Rows: max row psi2 sq lower
-- statement:
--   The Has Independent Mean Zero Isotropic Sub Gaussian Rows construction uses the max row psi2 sq lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2719-L2742
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2719-L2742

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

theorem RMT.HasIndependentMeanZeroIsotropicSubGaussianRows.max_row_psi2_sq_lower
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ) (hK : 0 < K) :
    1 / (4 * exp 1 ^ 2) ≤ K ^ 2 := by sorry
