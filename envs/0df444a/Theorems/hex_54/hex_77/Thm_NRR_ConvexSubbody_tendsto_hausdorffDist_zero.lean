-- Prove2me | Theorems.hex_54.hex_77.Thm_NRR_ConvexSubbody_tendsto_hausdorffDist_zero
-- name    : NRR.ConvexSubbody.tendsto_hausdorffDist_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:07:26.799312+00:00
-- url     : https://prove2.me/theorems/5477b648-2428-5b00-b4cd-83162604d512
-- title:
--   Convex Subbody: tendsto hausdorff Dist zero
-- statement:
--   Convergence of subbodies is witnessed by the Hausdorff distances tending to zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L97-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L97-L107

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.tendsto_hausdorffDist_zero
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀)) :
    Tendsto (fun a => Metric.hausdorffDist ((C a).body : Set Plane) (C₀.body : Set Plane))
      l (𝓝 0) := by sorry
