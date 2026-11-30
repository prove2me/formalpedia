-- Prove2me | Theorems.hex_74.hex_5c.Thm_LinearMap_IsSymmetric_re_inner_apply_self_eq_sum_eigenvalues_mul_norm_sq_repr
-- name    : LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_norm_sq_repr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:07.373014+00:00
-- url     : https://prove2.me/theorems/745ccb80-0f4c-5c77-9b16-309cddd77bd3
-- title:
--   Is Symmetric: re inner apply self eq sum eigenvalues mul norm sq repr
-- statement:
--   Rayleigh numerator in the self-adjoint eigenbasis: `Re <Tx,x>` is the eigenvalue-weighted
--   sum of squared coordinate magnitudes. This is the coordinate calculation behind the indexed
--   Courant-Fischer inequalities.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L834-L851
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L834-L851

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

theorem LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_norm_sq_repr {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (x : E) :
    RCLike.re (inner 𝕜 (T x) x) =
      ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by sorry
