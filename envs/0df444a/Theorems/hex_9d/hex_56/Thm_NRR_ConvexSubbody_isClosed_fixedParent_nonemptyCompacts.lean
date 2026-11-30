-- Prove2me | Theorems.hex_9d.hex_56.Thm_NRR_ConvexSubbody_isClosed_fixedParent_nonemptyCompacts
-- name    : NRR.ConvexSubbody.isClosed_fixedParent_nonemptyCompacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:12:07.957139+00:00
-- url     : https://prove2.me/theorems/9d566912-84fb-535a-b817-2972c092fbfd
-- title:
--   Convex Subbody: is Closed fixed Parent nonempty Compacts
-- statement:
--   The **fixed-parent containment locus** — nonempty compact sets contained in the parent body
--   `K` — is closed in the hyperspace `NonemptyCompacts Plane`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L83-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L83-L86

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.isClosed_fixedParent_nonemptyCompacts :
    IsClosed {C : TopologicalSpace.NonemptyCompacts Plane |
      (C : Set Plane) ⊆ (K : Set Plane)} := by sorry
