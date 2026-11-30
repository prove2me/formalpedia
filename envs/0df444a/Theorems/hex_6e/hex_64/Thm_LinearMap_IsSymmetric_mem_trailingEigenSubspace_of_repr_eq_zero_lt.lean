-- Prove2me | Theorems.hex_6e.hex_64.Thm_LinearMap_IsSymmetric_mem_trailingEigenSubspace_of_repr_eq_zero_lt
-- name    : LinearMap.IsSymmetric.mem_trailingEigenSubspace_of_repr_eq_zero_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:26.209218+00:00
-- url     : https://prove2.me/theorems/6e64b160-6006-53f3-9b7c-d1888edc7d58
-- title:
--   Is Symmetric: mem trailing Eigen Subspace of repr eq zero lt
-- statement:
--   If all coordinates before the cutoff vanish in the sorted eigenbasis, then the vector lies in the
--   trailing eigenspace from that cutoff.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L53-L76
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L53-L76

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {S : E →ₗ[𝕜] E}

theorem LinearMap.IsSymmetric.mem_trailingEigenSubspace_of_repr_eq_zero_lt
    (hS : S.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hzero : ∀ j : Fin n, j.1 < i.1 → (hS.eigenvectorBasis hn).repr x j = 0) :
    x ∈ hS.trailingEigenSubspace hn i := by sorry
