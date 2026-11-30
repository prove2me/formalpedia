-- Prove2me | Theorems.hex_cb.hex_4b.Thm_RMT_HasIndependentMeanZeroIsotropicSubGaussianRows_row_projection_iIndepFun
-- name    : RMT.HasIndependentMeanZeroIsotropicSubGaussianRows.row_projection_iIndepFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:01.362263+00:00
-- url     : https://prove2.me/theorems/cb4b52df-93ff-53ac-abc5-1709c8a88e2f
-- title:
--   Has Independent Mean Zero Isotropic Sub Gaussian Rows: row projection i Indep Fun
-- statement:
--   The Has Independent Mean Zero Isotropic Sub Gaussian Rows construction uses the row projection i Indep Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2515-L2521
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2515-L2521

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

theorem RMT.HasIndependentMeanZeroIsotropicSubGaussianRows.row_projection_iIndepFun {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω}
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    iIndepFun (fun i : Fin m => fun ω => inner ℝ (randomMatrixRowVector A i ω) x) μ := by sorry
