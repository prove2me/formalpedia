-- Prove2me | Theorems.hex_a3.hex_1a.Thm_NRR_ConvexSubbody_eventually_not_mem_of_not_mem
-- name    : NRR.ConvexSubbody.eventually_not_mem_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:30:52.476545+00:00
-- url     : https://prove2.me/theorems/a31a39ed-4058-5393-802f-c97ac6b91e23
-- title:
--   Convex Subbody: eventually not mem of not mem
-- statement:
--   The Convex Subbody construction uses the eventually not mem of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L148-L168
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L148-L168

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.eventually_not_mem_of_not_mem
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀))
    {x : Plane} (hx : x ∉ (C₀.body : Set Plane)) :
    ∀ᶠ a in l, x ∉ ((C a).body : Set Plane) := by sorry
