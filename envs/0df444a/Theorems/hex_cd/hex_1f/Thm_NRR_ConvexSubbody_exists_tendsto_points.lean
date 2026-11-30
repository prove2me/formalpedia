-- Prove2me | Theorems.hex_cd.hex_1f.Thm_NRR_ConvexSubbody_exists_tendsto_points
-- name    : NRR.ConvexSubbody.exists_tendsto_points
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:10:48.359346+00:00
-- url     : https://prove2.me/theorems/cd1f3d83-bf49-57e5-9c92-18f467dca2f9
-- title:
--   Convex Subbody: exists tendsto points
-- statement:
--   The Convex Subbody construction uses the exists tendsto points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L135-L142
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L135-L142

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

theorem NRR.ConvexSubbody.exists_tendsto_points
    {C : ℕ → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C atTop (𝓝 C₀))
    {x : Plane} (hx : x ∈ (C₀.body : Set Plane)) :
    ∃ xseq : ℕ → Plane,
      (∀ m, xseq m ∈ ((C m).body : Set Plane)) ∧
      Tendsto xseq atTop (𝓝 x) := by sorry
