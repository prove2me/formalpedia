-- Prove2me | Theorems.hex_65.hex_f0.Thm_RMT_upperTriangleQuadraticForm_tail_of_norm_le_one
-- name    : RMT.upperTriangleQuadraticForm_tail_of_norm_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:13.899795+00:00
-- url     : https://prove2.me/theorems/65f09fc3-4d86-5719-a29f-d36319f007a4
-- title:
--   RMT: upper Triangle Quadratic Form tail of norm le one
-- statement:
--   Fixed upper-triangle quadratic forms have the standard two-sided sub-Gaussian tail on the
--   Euclidean unit ball.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2220-L2237
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2220-L2237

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

theorem RMT.upperTriangleQuadraticForm_tail_of_norm_le_one {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (hK : 0 < K)
    (h_indep : iIndepFun (fun p : UpperTriangleIndex n => A p.val.1 p.val.2) μ)
    (hA_subG : ∀ p : UpperTriangleIndex n,
      HasSubgaussianMGF (A p.val.1 p.val.2) ⟨K ^ 2, sq_nonneg K⟩ μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) (hu : 0 < u) :
    (μ {ω |
      u ≤ |∑ p : UpperTriangleIndex n,
        upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω|}).toReal ≤
      2 * exp (-u ^ 2 / (8 * K ^ 2)) := by sorry
