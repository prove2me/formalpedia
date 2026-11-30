-- Prove2me | Theorems.hex_b9.hex_94.Thm_LinearMap_IsSymmetric_eigenvectorBasis_repr_eq_zero_of_mem_leadingEigenSubspace
-- name    : LinearMap.IsSymmetric.eigenvectorBasis_repr_eq_zero_of_mem_leadingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:13.116959+00:00
-- url     : https://prove2.me/theorems/b994c0e1-5d7b-5fb3-b3fc-7d93bfa23d00
-- title:
--   Is Symmetric: eigenvector Basis repr eq zero of mem leading Eigen Subspace
-- statement:
--   Vectors in the leading eigenspace have zero coordinates outside the selected leading block.
--   This is the support calculation used in the lower-bound half of the indexed
--   Courant-Fischer theorem.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L872-L894
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L872-L894

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem LinearMap.IsSymmetric.eigenvectorBasis_repr_eq_zero_of_mem_leadingEigenSubspace {n k : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n)
    {j : Fin n} (hj : k ≤ j.1) {x : E}
    (hx : x ∈ hT.leadingEigenSubspace hn hk) :
    (hT.eigenvectorBasis hn).repr x j = 0 := by sorry
