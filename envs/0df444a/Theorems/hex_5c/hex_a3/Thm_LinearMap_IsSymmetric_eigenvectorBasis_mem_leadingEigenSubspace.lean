-- Prove2me | Theorems.hex_5c.hex_a3.Thm_LinearMap_IsSymmetric_eigenvectorBasis_mem_leadingEigenSubspace
-- name    : LinearMap.IsSymmetric.eigenvectorBasis_mem_leadingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:21.814521+00:00
-- url     : https://prove2.me/theorems/5ca3193e-bcf7-5241-a324-5bbff213975a
-- title:
--   Is Symmetric: eigenvector Basis mem leading Eigen Subspace
-- statement:
--   The eigenbasis vectors used to define `leadingEigenSubspace` belong to it.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L738-L741
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L738-L741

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

theorem LinearMap.IsSymmetric.eigenvectorBasis_mem_leadingEigenSubspace {n k : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n) (i : Fin k) :
    hT.eigenvectorBasis hn (Fin.castLE hk i) ∈ hT.leadingEigenSubspace hn hk := by sorry
