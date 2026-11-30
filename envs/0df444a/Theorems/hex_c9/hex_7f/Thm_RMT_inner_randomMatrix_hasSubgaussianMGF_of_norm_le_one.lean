-- Prove2me | Theorems.hex_c9.hex_7f.Thm_RMT_inner_randomMatrix_hasSubgaussianMGF_of_norm_le_one
-- name    : RMT.inner_randomMatrix_hasSubgaussianMGF_of_norm_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:42.141236+00:00
-- url     : https://prove2.me/theorems/c97f1fac-0692-5b1e-9a0e-50b419109808
-- title:
--   RMT: inner random Matrix has Subgaussian MGF of norm le one
-- statement:
--   Unit-ball specialization of `inner_randomMatrix_hasSubgaussianMGF`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2128-L2151
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2128-L2151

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

theorem RMT.inner_randomMatrix_hasSubgaussianMGF_of_norm_le_one {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    HasSubgaussianMGF
      (fun ω => inner ℝ ((randomMatrix A ω).toEuclideanLin x) y)
      ⟨K ^ 2, sq_nonneg K⟩ μ := by sorry
