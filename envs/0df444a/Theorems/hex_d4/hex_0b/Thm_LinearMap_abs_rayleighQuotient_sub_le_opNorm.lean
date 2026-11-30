-- Prove2me | Theorems.hex_d4.hex_0b.Thm_LinearMap_abs_rayleighQuotient_sub_le_opNorm
-- name    : LinearMap.abs_rayleighQuotient_sub_le_opNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:25:30.461132+00:00
-- url     : https://prove2.me/theorems/d40bd25c-1075-522c-8f00-df540f38f151
-- title:
--   Linear Map: abs rayleigh Quotient sub le op Norm
-- statement:
--   Rayleigh quotients change by at most the operator norm of the perturbation.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L71-L76
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L71-L76

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]

theorem LinearMap.abs_rayleighQuotient_sub_le_opNorm (A B : E →ₗ[𝕜] E) (x : E) :
    |rayleighQuotient A x - rayleighQuotient B x| ≤
      ‖(A - B).toContinuousLinearMap‖ := by sorry
