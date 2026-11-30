-- Prove2me | Theorems.hex_ce.hex_64.Thm_LinearMap_IsSymmetric_eigenvalues_last_eq_iInf_rayleighQuotient
-- name    : LinearMap.IsSymmetric.eigenvalues_last_eq_iInf_rayleighQuotient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:21.028895+00:00
-- url     : https://prove2.me/theorems/ce64f9dc-d145-5ee9-b5f2-39256c75f270
-- title:
--   Is Symmetric: eigenvalues last eq i Inf rayleigh Quotient
-- statement:
--   Endpoint case of HDP Theorem 4.1.6: the smallest sorted eigenvalue is the global infimum of the
--   Rayleigh quotient.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1180-L1209
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1180-L1209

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

theorem LinearMap.IsSymmetric.eigenvalues_last_eq_iInf_rayleighQuotient {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn (Fin.last n) =
      ⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x := by sorry
