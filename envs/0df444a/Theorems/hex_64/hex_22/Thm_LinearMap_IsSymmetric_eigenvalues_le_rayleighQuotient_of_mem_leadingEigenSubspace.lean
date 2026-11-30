-- Prove2me | Theorems.hex_64.hex_22.Thm_LinearMap_IsSymmetric_eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace
-- name    : LinearMap.IsSymmetric.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:07.315467+00:00
-- url     : https://prove2.me/theorems/64224673-b657-54fc-a10a-b23ae14903be
-- title:
--   Is Symmetric: eigenvalues le rayleigh Quotient of mem leading Eigen Subspace
-- statement:
--   On the leading eigenspace through `i`, every nonzero vector has Rayleigh quotient at least the
--   `i`th eigenvalue. This is the lower inequality used in the `max_dim min` half of the indexed
--   Courant-Fischer theorem.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L931-L960
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L931-L960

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

theorem LinearMap.IsSymmetric.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hx : x ∈ hT.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2))
    (hx0 : x ≠ 0) :
    hT.eigenvalues hn i ≤ LinearMap.rayleighQuotient T x := by sorry
