-- Prove2me | Theorems.hex_6d.hex_ea.Thm_NRR_ConvexSubbody_tendsto_indicator_ae
-- name    : NRR.ConvexSubbody.tendsto_indicator_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:25:48.705439+00:00
-- url     : https://prove2.me/theorems/6dea44f6-a8e4-5c3c-9256-b47b34d39d4b
-- title:
--   Convex Subbody: tendsto indicator ae
-- statement:
--   The Convex Subbody construction uses the tendsto indicator ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L48-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L48-L68

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.tendsto_indicator_ae
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀)) :
    ∀ᵐ x ∂volume,
      Tendsto
        (fun a =>
          ((C a).body : Set Plane).indicator (fun _ => (1 : ℝ)) x)
        l
        (𝓝
          ((C₀.body : Set Plane).indicator (fun _ => (1 : ℝ)) x)) := by sorry
