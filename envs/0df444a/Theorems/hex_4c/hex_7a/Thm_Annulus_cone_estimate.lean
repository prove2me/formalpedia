-- Prove2me | Theorems.hex_4c.hex_7a.Thm_Annulus_cone_estimate
-- name    : Annulus.cone_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:38.866318+00:00
-- url     : https://prove2.me/theorems/4c7acb2b-8047-5ae9-8212-67567bc80eb9
-- title:
--   Annulus: cone estimate
-- statement:
--   Convex cone estimate via disjoint homothetic copies.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cone.lean#L36-L131
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cone.lean#L36-L131

module
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
set_option maxHeartbeats 1000000

theorem Annulus.cone_estimate {C : Set Plane} (hC : Convex ℝ C) {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (hK : MeasurableSet (C ∩ closedBall 0 r)) {v : Plane} (hv : v ∈ C)
    (hvn : 32 * L * r < ‖v‖) :
    ENNReal.ofReal (2 * L) * volume (C ∩ closedBall 0 r) ≤ volume C := by sorry
