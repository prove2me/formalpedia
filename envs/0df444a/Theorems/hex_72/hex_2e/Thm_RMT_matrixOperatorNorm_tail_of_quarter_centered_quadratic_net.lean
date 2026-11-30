-- Prove2me | Theorems.hex_72.hex_2e.Thm_RMT_matrixOperatorNorm_tail_of_quarter_centered_quadratic_net
-- name    : RMT.matrixOperatorNorm_tail_of_quarter_centered_quadratic_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:18.182877+00:00
-- url     : https://prove2.me/theorems/722e9281-db0d-59f1-b056-5a1e23e98cec
-- title:
--   RMT: matrix Operator Norm tail of quarter centered quadratic net
-- statement:
--   Symmetric finite-net operator-norm tail, assuming the deterministic upper-triangle
--   representation of every quadratic form.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2291-L2328
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2291-L2328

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

theorem RMT.matrixOperatorNorm_tail_of_quarter_centered_quadratic_net {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (N : CenteredMatrixBilinearNet n n (1 / 4))
    (hA_symm : ∀ ω, (randomMatrix A ω).IsSymm)
    (h_repr : ∀ ω x,
      inner ℝ ((randomMatrix A ω).toEuclideanLin x) x =
        ∑ p : UpperTriangleIndex n,
          upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω)
    (hK : 0 < K)
    (h_indep : iIndepFun (fun p : UpperTriangleIndex n => A p.val.1 p.val.2) μ)
    (hA_subG : ∀ p : UpperTriangleIndex n,
      HasSubgaussianMGF (A p.val.1 p.val.2) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * (N.domainNet.card : ℝ) * exp (-u ^ 2 / (8 * K ^ 2)) := by sorry
