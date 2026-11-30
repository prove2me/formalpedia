-- Prove2me | Theorems.hex_65.hex_c1.Thm_RMT_matrixOperatorNorm_tail_le_of_entrywise_subgaussian
-- name    : RMT.matrixOperatorNorm_tail_le_of_entrywise_subgaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:24.351746+00:00
-- url     : https://prove2.me/theorems/65c18b91-1b42-599f-8e9e-d3ece86f2fdb
-- title:
--   RMT: matrix Operator Norm tail le of entrywise subgaussian
-- statement:
--   The RMT construction uses the matrix Operator Norm tail le of entrywise subgaussian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2428-L2452
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2428-L2452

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

theorem RMT.matrixOperatorNorm_tail_le_of_entrywise_subgaussian {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (hK : 0 < K)
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * 17 ^ (m + n) * exp (-u ^ 2 / (2 * K ^ 2)) := by sorry
