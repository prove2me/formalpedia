-- Prove2me | Theorems.hex_ad.hex_13.Thm_LinearMap_eckartYoungMirskyApproximant_opNorm_error_eq
-- name    : LinearMap.eckartYoungMirskyApproximant_opNorm_error_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:22.509745+00:00
-- url     : https://prove2.me/theorems/ad13c9ac-f26c-5f55-9268-30dc60c8a68f
-- title:
--   Linear Map: eckart Young Mirsky Approximant op Norm error eq
-- statement:
--   The canonical rank-`k` truncation attains the operator-norm Eckart-Young-Mirsky value.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L319-L327
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L319-L327

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem LinearMap.eckartYoungMirskyApproximant_opNorm_error_eq
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k < n) :
    ‖(T - T.eckartYoungMirskyApproximant hn (Nat.le_of_lt hk)).toContinuousLinearMap‖ =
      T.singularValues k := by sorry
