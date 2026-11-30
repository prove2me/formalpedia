-- Prove2me | Theorems.hex_5c.hex_cf.Thm_LinearMap_IsSymmetric_eigenvalues_eq_courantFischerMinMax_sub
-- name    : LinearMap.IsSymmetric.eigenvalues_eq_courantFischerMinMax_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:07.578868+00:00
-- url     : https://prove2.me/theorems/5ccf63ab-18c1-5152-9f30-a0da6e932a70
-- title:
--   Is Symmetric: eigenvalues eq courant Fischer Min Max sub
-- statement:
--   Indexed `min_dim max` side of HDP Theorem 4.1.6, using zero-based `Fin n` indices:
--   the `i`th decreasingly ordered eigenvalue is the smallest possible maximum Rayleigh quotient
--   over `(n - i)`-dimensional subspaces.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1063-L1121
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1063-L1121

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

theorem LinearMap.IsSymmetric.eigenvalues_eq_courantFischerMinMax_sub {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    hT.eigenvalues hn i = LinearMap.courantFischerMinMax T (n - i.1) := by sorry
