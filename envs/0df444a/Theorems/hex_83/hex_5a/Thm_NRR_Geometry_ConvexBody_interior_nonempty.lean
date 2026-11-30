-- Prove2me | Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty
-- name    : NRR.Geometry.ConvexBody.interior_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:32:03.491792+00:00
-- url     : https://prove2.me/theorems/835af30e-cf2c-5873-b05b-1ac915152ea0
-- title:
--   Convex Body: interior nonempty
-- statement:
--   The carrier of a convex body has nonempty interior.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L88-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L88-L89

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.interior_nonempty (K : ConvexBody E) : (interior (K : Set E)).Nonempty := by sorry
