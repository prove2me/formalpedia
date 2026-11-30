-- Prove2me | Theorems.hex_b2.hex_40.Thm_LinearMap_sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self
-- name    : LinearMap.sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:17.550889+00:00
-- url     : https://prove2.me/theorems/b240290b-0524-5347-bb88-6dda88d8b17d
-- title:
--   Linear Map: sq singular Quotient eq rayleigh Quotient adjoint comp self
-- statement:
--   The squared singular quotient is the Rayleigh quotient of the positive Gram operator `T†T`.
--   This is the algebraic bridge from HDP Corollary 4.1.7 to Theorem 4.1.6.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L415-L421
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L415-L421

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) (x : E) :
    singularQuotient T x ^ 2 =
      rayleighQuotient (LinearMap.adjoint T ∘ₗ T) x := by sorry
