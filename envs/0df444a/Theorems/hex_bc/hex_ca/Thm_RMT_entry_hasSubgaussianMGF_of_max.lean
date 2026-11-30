-- Prove2me | Theorems.hex_bc.hex_ca.Thm_RMT_entry_hasSubgaussianMGF_of_max
-- name    : RMT.entry_hasSubgaussianMGF_of_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:56:54.37459+00:00
-- url     : https://prove2.me/theorems/bccad08a-7137-5fdc-a4c6-33172153abc4
-- title:
--   RMT: entry has Subgaussian MGF of max
-- statement:
--   If `K` is the maximum entrywise ψ₂ scale, then each entry has an MGF sub-Gaussian
--   certificate at scale `K`. This uses the closed-infimum lemma for `subGaussianPsi2Norm`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1455-L1465
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1455-L1465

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

theorem RMT.entry_hasSubgaussianMGF_of_max {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (hK_def : K = maxMatrixEntrySubGaussianPsi2Norm A μ)
    (hfinite : ∀ i j, HasFiniteSubGaussianPsi2Norm (A i j) μ)
    (i : Fin m) (j : Fin n) :
    HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ := by sorry
