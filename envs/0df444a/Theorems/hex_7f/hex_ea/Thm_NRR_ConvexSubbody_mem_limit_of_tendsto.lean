-- Prove2me | Theorems.hex_7f.hex_ea.Thm_NRR_ConvexSubbody_mem_limit_of_tendsto
-- name    : NRR.ConvexSubbody.mem_limit_of_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:33.983211+00:00
-- url     : https://prove2.me/theorems/7fea3ea2-7f38-577e-bbee-270879f918aa
-- title:
--   Convex Subbody: mem limit of tendsto
-- statement:
--   The Convex Subbody construction uses the mem limit of tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L102-L129
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L102-L129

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

theorem NRR.ConvexSubbody.mem_limit_of_tendsto
    {α : Type*} {l : Filter α} [NeBot l]
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    {x : α → Plane} {x₀ : Plane}
    (hC : Tendsto C l (𝓝 C₀))
    (hx : Tendsto x l (𝓝 x₀))
    (hmem : ∀ᶠ a in l, x a ∈ ((C a).body : Set Plane)) :
    x₀ ∈ (C₀.body : Set Plane) := by sorry
