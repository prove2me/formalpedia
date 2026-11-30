-- Prove2me | Theorems.hex_9f.hex_ae.Thm_LinearMap_finrank_range_eckartYoungMirskyApproximant_eq_of_finrank_range_eq
-- name    : LinearMap.finrank_range_eckartYoungMirskyApproximant_eq_of_finrank_range_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:59.413168+00:00
-- url     : https://prove2.me/theorems/9fae7f01-1ceb-535c-824d-be40bef88deb
-- title:
--   Linear Map: finrank range eckart Young Mirsky Approximant eq of finrank range eq
-- statement:
--   If `T` has full column rank, then the Eckart-Young-Mirsky approximant has rank exactly `k`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L126-L156
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L126-L156

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem LinearMap.finrank_range_eckartYoungMirskyApproximant_eq_of_finrank_range_eq
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n)
    (hTfull : finrank 𝕜 T.range = n) (hk : k ≤ n) :
    finrank 𝕜 (T.eckartYoungMirskyApproximant hn hk).range = k := by sorry
