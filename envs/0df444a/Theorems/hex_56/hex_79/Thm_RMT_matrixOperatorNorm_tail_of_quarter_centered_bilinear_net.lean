-- Prove2me | Theorems.hex_56.hex_79.Thm_RMT_matrixOperatorNorm_tail_of_quarter_centered_bilinear_net
-- name    : RMT.matrixOperatorNorm_tail_of_quarter_centered_bilinear_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:23.420809+00:00
-- url     : https://prove2.me/theorems/5679702b-e49a-5a34-af70-5c91ddba0492
-- title:
--   RMT: matrix Operator Norm tail of quarter centered bilinear net
-- statement:
--   Finite-net tail bound for the operator norm. For a centered quarter-net of the two Euclidean
--   unit spheres, the event `‖A‖ > 2u` is contained in the union of the fixed bilinear-form tail
--   events over all net pairs.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2363-L2426
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2363-L2426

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

theorem RMT.matrixOperatorNorm_tail_of_quarter_centered_bilinear_net {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (N : CenteredMatrixBilinearNet m n (1 / 4)) (hK : 0 < K)
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * ((N.domainNet.card * N.codomainNet.card : ℕ) : ℝ) *
        exp (-u ^ 2 / (2 * K ^ 2)) := by sorry
