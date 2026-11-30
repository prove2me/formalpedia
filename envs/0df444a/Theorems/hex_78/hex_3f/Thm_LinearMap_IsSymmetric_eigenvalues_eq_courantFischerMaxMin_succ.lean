-- Prove2me | Theorems.hex_78.hex_3f.Thm_LinearMap_IsSymmetric_eigenvalues_eq_courantFischerMaxMin_succ
-- name    : LinearMap.IsSymmetric.eigenvalues_eq_courantFischerMaxMin_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:39.346349+00:00
-- url     : https://prove2.me/theorems/783f408f-5669-5875-a6b0-1322983c1c14
-- title:
--   Is Symmetric: eigenvalues eq courant Fischer Max Min succ
-- statement:
--   Indexed `max_dim min` side of HDP Theorem 4.1.6, using zero-based `Fin n` indices:
--   the `i`th decreasingly ordered eigenvalue is the largest possible minimum Rayleigh quotient
--   over `(i + 1)`-dimensional subspaces.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1001-L1056
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1001-L1056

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

theorem LinearMap.IsSymmetric.eigenvalues_eq_courantFischerMaxMin_succ {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    hT.eigenvalues hn i = LinearMap.courantFischerMaxMin T (i.1 + 1) := by sorry
