-- Prove2me | Theorems.hex_d4.hex_d7.Thm_LinearMap_finrank_range_eckartYoungMirskyApproximant_le
-- name    : LinearMap.finrank_range_eckartYoungMirskyApproximant_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:00.074307+00:00
-- url     : https://prove2.me/theorems/d4d7a913-14f3-541f-9e4c-8b87100e69a5
-- title:
--   Linear Map: finrank range eckart Young Mirsky Approximant le
-- statement:
--   The Eckart-Young-Mirsky approximant has rank at most `k`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L112-L121
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L112-L121

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem LinearMap.finrank_range_eckartYoungMirskyApproximant_le
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n) (hk : k ≤ n) :
    finrank 𝕜 (T.eckartYoungMirskyApproximant hn hk).range ≤ k := by sorry
