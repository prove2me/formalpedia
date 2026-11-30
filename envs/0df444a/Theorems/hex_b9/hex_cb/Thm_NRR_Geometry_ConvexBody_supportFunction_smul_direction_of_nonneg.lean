-- Prove2me | Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
-- name    : NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:01.825323+00:00
-- url     : https://prove2.me/theorems/b9cb460f-8b1d-5b16-8696-8b5ce626ae31
-- title:
--   Convex Body: support Function smul direction of nonneg
-- statement:
--   **Positive homogeneity (nonnegative scalar).** `h_K(c u) = c · h_K(u)` for `0 ≤ c`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L63-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L63-L76

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
    (K : ConvexBody E) {c : ℝ} (hc : 0 ≤ c) (u : E) :
    supportFunction K (c • u) = c * supportFunction K u := by sorry
