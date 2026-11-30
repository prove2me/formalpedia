-- Prove2me | Theorems.hex_8d.hex_60.Thm_RMT_row_inner_hasSubgaussianMGF_of_max_row_psi2
-- name    : RMT.row_inner_hasSubgaussianMGF_of_max_row_psi2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:41.740637+00:00
-- url     : https://prove2.me/theorems/8d60c188-342a-5903-845b-83c95fc7b1a2
-- title:
--   RMT: row inner has Subgaussian MGF of max row psi2
-- statement:
--   The RMT construction uses the row inner has Subgaussian MGF of max row psi2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1438-L1449
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1438-L1449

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

theorem RMT.row_inner_hasSubgaussianMGF_of_max_row_psi2 {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hfinite : ∀ i, HasFiniteSubGaussianVectorPsi2Norm (randomMatrixRowVector A i) μ)
    (i : Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    HasSubgaussianMGF (fun ω => inner ℝ (randomMatrixRowVector A i ω) x)
      ⟨K ^ 2, sq_nonneg K⟩ μ := by sorry
