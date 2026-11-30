-- Prove2me | Theorems.hex_4c.hex_b6.Thm_NRR_ConvexSubbody_compact_range
-- name    : NRR.ConvexSubbody.compact_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:26:45.557955+00:00
-- url     : https://prove2.me/theorems/4cb6fb39-1f1f-5360-aa16-28511129a8cd
-- title:
--   Convex Subbody: compact range
-- statement:
--   The image of a compact space under a continuous map into `ConvexSubbody K` has compact range.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Compactness.lean#L79-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Compactness.lean#L79-L83

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.compact_range
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ConvexSubbody K)) :
    IsCompact (Set.range f) := by sorry
