-- Prove2me | Theorems.hex_a8.hex_0c.Thm_ThreeFlowTheorem_three_flow_of_six_edge_connected
-- name    : ThreeFlowTheorem.three_flow_of_six_edge_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:56:18.327009+00:00
-- url     : https://prove2.me/theorems/a80cbad1-4bb9-577d-84b7-dc374cb042ce
-- title:
--   Three Flow Theorem: three flow of six edge connected
-- statement:
--   **Lovász–Thomassen–Wu–Zhang (2013).** Every 6-edge-connected graph has a nowhere-zero
--   3-flow.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/Solution.lean#L41-L44
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/Solution.lean#L41-L44

module
public import Mathlib
public import Definitions.hex_fa.hex_19.Def_ThreeFlowLib_ThreeFlow
public import Definitions.hex_85.hex_1b.Def_ThreeFlowLib_Solution
public import Theorems.hex_3e.hex_41.Thm_ThreeFlow_three_flow_of_six_edge_connected

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ThreeFlowTheorem
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ThreeFlowTheorem.three_flow_of_six_edge_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsEdgeConnected 6) :
    ∃ φ : G.Dart → ℤ, IsNowhereZeroFlow G 3 φ := by sorry
