-- Prove2me | Theorems.hex_97.hex_59.Thm_LinearMap_IsSymmetric_rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
-- name    : LinearMap.IsSymmetric.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:07.97482+00:00
-- url     : https://prove2.me/theorems/9759189e-f992-5833-85f3-32f36913954a
-- title:
--   Is Symmetric: rayleigh Quotient le eigenvalues of mem trailing Eigen Subspace
-- statement:
--   On the trailing eigenspace from `i`, every nonzero vector has Rayleigh quotient at most the
--   `i`th eigenvalue. This is the upper inequality used in the `min_dim max` half of the indexed
--   Courant-Fischer theorem.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L967-L994
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L967-L994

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

theorem LinearMap.IsSymmetric.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hx : x ∈ hT.trailingEigenSubspace hn i) (hx0 : x ≠ 0) :
    LinearMap.rayleighQuotient T x ≤ hT.eigenvalues hn i := by sorry
