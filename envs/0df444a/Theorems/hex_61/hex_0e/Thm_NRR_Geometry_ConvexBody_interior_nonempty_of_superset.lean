-- Prove2me | Theorems.hex_61.hex_0e.Thm_NRR_Geometry_ConvexBody_interior_nonempty_of_superset
-- name    : NRR.Geometry.ConvexBody.interior_nonempty_of_superset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:11:32.41819+00:00
-- url     : https://prove2.me/theorems/610ef2b6-0fe6-5a9c-9a93-80cbc5fd3f3f
-- title:
--   Convex Body: interior nonempty of superset
-- statement:
--   If a convex body is contained in a set `s`, then `s` has nonempty interior.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean#L50-L53
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean#L50-L53

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

theorem NRR.Geometry.ConvexBody.interior_nonempty_of_superset (K : ConvexBody E) {s : Set E}
    (hKs : (K : Set E) ⊆ s) :
    (interior s).Nonempty := by sorry
