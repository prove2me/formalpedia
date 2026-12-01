-- Prove2me | Theorems.hex_b8.hex_a5.Thm_ThreeFlow_six_le_cut
-- name    : ThreeFlow.six_le_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:00:02.968477+00:00
-- url     : https://prove2.me/theorems/b8a55cdd-b3b7-5a0d-a121-ef1f28c0e454
-- title:
--   Three Flow: six le cut
-- statement:
--   Every proper nonempty set of vertices of a `6`-edge-connected graph has at least `6` crossing
--   edges.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowBridge.lean#L57-L94
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowBridge.lean#L57-L94

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
public import Definitions.hex_5b.hex_3b.Def_ThreeFlowLib_ThreeFlowBridge
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem ThreeFlow.six_le_cut (hG : G.IsEdgeConnected 6) (A : Finset (Option V)) (hA : none ∉ A)
    (hne : A.Nonempty) (hfull : insert none A ≠ univ) : 6 ≤ ((toMG G).cut A).card := by sorry
