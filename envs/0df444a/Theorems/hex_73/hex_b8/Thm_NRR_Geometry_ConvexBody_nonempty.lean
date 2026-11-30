-- Prove2me | Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty
-- name    : NRR.Geometry.ConvexBody.nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:32:43.211168+00:00
-- url     : https://prove2.me/theorems/73b84577-0bc7-4c74-a716-fae899a6a3a3
-- title:
--   Convex Body: nonempty
-- statement:
--   A convex body is nonempty (its interior is nonempty and the interior is contained in it).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L92-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean#L92-L93

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.nonempty (K : ConvexBody E) : (K : Set E).Nonempty := by sorry
