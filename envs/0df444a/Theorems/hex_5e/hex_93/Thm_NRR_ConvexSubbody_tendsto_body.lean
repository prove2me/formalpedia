-- Prove2me | Theorems.hex_5e.hex_93.Thm_NRR_ConvexSubbody_tendsto_body
-- name    : NRR.ConvexSubbody.tendsto_body
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:24:13.311784+00:00
-- url     : https://prove2.me/theorems/5e93cf6e-ff85-5368-96db-985d7ac9ff56
-- title:
--   Convex Subbody: tendsto body
-- statement:
--   Convergence of subbodies pushes forward to convergence of their hyperspace images.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L89-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L89-L94

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.tendsto_body
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀)) :
    Tendsto (fun a => (C a).toNonemptyCompacts) l (𝓝 C₀.toNonemptyCompacts) := by sorry
