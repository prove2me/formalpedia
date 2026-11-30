-- Prove2me | Theorems.hex_78.hex_ee.Thm_NRR_Geometry_ConvexBody_supportFunction_lipschitz_with_radius
-- name    : NRR.Geometry.ConvexBody.supportFunction_lipschitz_with_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:58.395094+00:00
-- url     : https://prove2.me/theorems/78ee0c86-2a4b-4152-be70-5f0697e27f4a
-- title:
--   Convex Body: support Function lipschitz with radius
-- statement:
--   **Lipschitz estimate.** If every point of `K` has norm at most `R`, the support function is
--   `R`-Lipschitz: `|h_K(u) - h_K(v)| ≤ R · ‖u - v‖`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L56-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L56-L75

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.supportFunction_lipschitz_with_radius
    (K : ConvexBody E) {R : ℝ}
    (hR : ∀ x ∈ (K : Set E), ‖x‖ ≤ R) :
    ∀ u v : E,
      |supportFunction K u - supportFunction K v| ≤ R * ‖u - v‖ := by sorry
