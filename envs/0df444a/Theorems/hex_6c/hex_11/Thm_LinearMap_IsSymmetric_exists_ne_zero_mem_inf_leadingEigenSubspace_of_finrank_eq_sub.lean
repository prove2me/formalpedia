-- Prove2me | Theorems.hex_6c.hex_11.Thm_LinearMap_IsSymmetric_exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub
-- name    : LinearMap.IsSymmetric.exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:06.63963+00:00
-- url     : https://prove2.me/theorems/6c114be8-6151-5925-9a7d-09034412d668
-- title:
--   Is Symmetric: exists ne zero mem inf leading Eigen Subspace of finrank eq sub
-- statement:
--   Any `(n - i)`-dimensional subspace intersects the leading eigenspace through index `i`
--   nontrivially. This is the dimension-counting half of the lower bound for the `min_dim max`
--   Courant-Fischer formula.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L800-L807
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L800-L807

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

theorem LinearMap.IsSymmetric.exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    (U : Submodule 𝕜 E) (hU : finrank 𝕜 U = n - i.1) :
    ∃ x : E, x ∈ U ∧ x ∈ hT.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2) ∧ x ≠ 0 := by sorry
