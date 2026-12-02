-- Prove2me | Theorems.hex_c2.hex_12.Thm_Besicovitch_exists_isClopen_between_connectedComponent
-- name    : Besicovitch.exists_isClopen_between_connectedComponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:35.549572+00:00
-- url     : https://prove2.me/theorems/c212d8ae-4b18-56b3-a249-45cc73d8a32c
-- title:
--   Besicovitch: exists is Clopen between connected Component
-- statement:
--   In a compact Hausdorff space, a connected component contained in an open set has a clopen
--   neighborhood contained in that open set.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Topology/ConnectedComponent.lean#L54-L70
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Topology/ConnectedComponent.lean#L54-L70

module
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch

theorem Besicovitch.exists_isClopen_between_connectedComponent {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {x : X} {U : Set X} (hU : IsOpen U)
    (hcomponent : connectedComponent x ⊆ U) :
    ∃ H : Set X, IsClopen H ∧ connectedComponent x ⊆ H ∧ H ⊆ U := by sorry
