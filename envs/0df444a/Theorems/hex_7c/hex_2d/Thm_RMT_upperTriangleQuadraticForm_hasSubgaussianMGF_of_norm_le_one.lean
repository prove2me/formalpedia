-- Prove2me | Theorems.hex_7c.hex_2d.Thm_RMT_upperTriangleQuadraticForm_hasSubgaussianMGF_of_norm_le_one
-- name    : RMT.upperTriangleQuadraticForm_hasSubgaussianMGF_of_norm_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:02.062646+00:00
-- url     : https://prove2.me/theorems/7c2df16e-5edf-5cac-bb95-046e34147836
-- title:
--   RMT: upper Triangle Quadratic Form has Subgaussian MGF of norm le one
-- statement:
--   The RMT construction uses the upper Triangle Quadratic Form has Subgaussian MGF of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2066-L2083
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2066-L2083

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

theorem RMT.upperTriangleQuadraticForm_hasSubgaussianMGF_of_norm_le_one {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (h_indep : iIndepFun (fun p : UpperTriangleIndex n => A p.val.1 p.val.2) μ)
    (hA_subG : ∀ p : UpperTriangleIndex n,
      HasSubgaussianMGF (A p.val.1 p.val.2) ⟨K ^ 2, sq_nonneg K⟩ μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    HasSubgaussianMGF
      (fun ω => ∑ p : UpperTriangleIndex n,
        upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω)
      ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ := by sorry
