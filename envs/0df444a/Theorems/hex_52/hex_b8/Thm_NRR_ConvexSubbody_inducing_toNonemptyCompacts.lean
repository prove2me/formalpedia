-- Prove2me | Theorems.hex_52.hex_b8.Thm_NRR_ConvexSubbody_inducing_toNonemptyCompacts
-- name    : NRR.ConvexSubbody.inducing_toNonemptyCompacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:10:21.041408+00:00
-- url     : https://prove2.me/theorems/52b84f59-71f6-4a1e-aa99-9d2abb61d3f4
-- title:
--   Convex Subbody: inducing to Nonempty Compacts
-- statement:
--   The forgetful map to `NonemptyCompacts` is inducing (the inherited topology is the pullback
--   of the hyperspace topology). Named `inducing_toNonemptyCompacts`; the current Mathlib predicate
--   is `Topology.IsInducing`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L67-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L67-L69

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.inducing_toNonemptyCompacts :
    IsInducing (ConvexSubbody.toNonemptyCompacts (K := K)) := by sorry
