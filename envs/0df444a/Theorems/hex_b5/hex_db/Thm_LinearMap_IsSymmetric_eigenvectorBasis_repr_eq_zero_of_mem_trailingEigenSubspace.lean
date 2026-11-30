-- Prove2me | Theorems.hex_b5.hex_db.Thm_LinearMap_IsSymmetric_eigenvectorBasis_repr_eq_zero_of_mem_trailingEigenSubspace
-- name    : LinearMap.IsSymmetric.eigenvectorBasis_repr_eq_zero_of_mem_trailingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:14.411749+00:00
-- url     : https://prove2.me/theorems/b5db9198-49c6-5f97-af4e-17271c38a9db
-- title:
--   Is Symmetric: eigenvector Basis repr eq zero of mem trailing Eigen Subspace
-- statement:
--   Vectors in the trailing eigenspace have zero coordinates before the selected trailing block.
--   This is the support calculation used in the upper-bound half of the indexed
--   Courant-Fischer theorem.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L901-L924
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L901-L924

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

theorem LinearMap.IsSymmetric.eigenvectorBasis_repr_eq_zero_of_mem_trailingEigenSubspace {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    {j : Fin n} (hj : j.1 < i.1) {x : E}
    (hx : x ∈ hT.trailingEigenSubspace hn i) :
    (hT.eigenvectorBasis hn).repr x j = 0 := by sorry
