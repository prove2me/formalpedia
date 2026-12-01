-- Prove2me | Theorems.hex_80.hex_23.Thm_ThreeFlow_ebtw_sum_le_cut
-- name    : ThreeFlow.ebtw_sum_le_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:37:38.24642+00:00
-- url     : https://prove2.me/theorems/8023d038-9389-5b74-9154-cf2e548547f0
-- title:
--   Three Flow: ebtw sum le cut
-- statement:
--   Edges leaving `X` towards pairwise disjoint sets outside `X`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L76-L108
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L76-L108

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.ebtw_sum_le_cut (M : MG V E) {X Y1 Y2 Y3 Y4 : Finset V}
    (h1 : Disjoint X Y1) (h2 : Disjoint X Y2) (h3 : Disjoint X Y3) (h4 : Disjoint X Y4)
    (h12 : Disjoint Y1 Y2) (h13 : Disjoint Y1 Y3) (h14 : Disjoint Y1 Y4)
    (h23 : Disjoint Y2 Y3) (h24 : Disjoint Y2 Y4) (h34 : Disjoint Y3 Y4) :
    ebtw M X Y1 + ebtw M X Y2 + ebtw M X Y3 + ebtw M X Y4 ≤ (M.cut X).card := by sorry
