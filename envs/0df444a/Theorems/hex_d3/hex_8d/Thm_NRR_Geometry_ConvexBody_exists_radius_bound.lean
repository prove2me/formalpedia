-- Prove2me | Theorems.hex_d3.hex_8d.Thm_NRR_Geometry_ConvexBody_exists_radius_bound
-- name    : NRR.Geometry.ConvexBody.exists_radius_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:36.794032+00:00
-- url     : https://prove2.me/theorems/d38dbd9a-cf8e-4e37-911d-356e22aaed45
-- title:
--   Convex Body: exists radius bound
-- statement:
--   **Existence of a radius bound.** Every convex body is bounded, so there is `R ≥ 0` with
--   `‖x‖ ≤ R` for all `x ∈ K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L42-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L42-L52

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.exists_radius_bound (K : ConvexBody E) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ (K : Set E), ‖x‖ ≤ R := by sorry
