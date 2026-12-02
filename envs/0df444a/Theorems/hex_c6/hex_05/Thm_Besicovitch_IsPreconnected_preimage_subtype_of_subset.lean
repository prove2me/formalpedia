-- Prove2me | Theorems.hex_c6.hex_05.Thm_Besicovitch_IsPreconnected_preimage_subtype_of_subset
-- name    : Besicovitch.IsPreconnected.preimage_subtype_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:07.268006+00:00
-- url     : https://prove2.me/theorems/c605ce12-04c9-58a1-af52-51d1216f2d2a
-- title:
--   Is Preconnected: preimage subtype of subset
-- statement:
--   A preconnected subset remains preconnected when viewed inside a larger subtype.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Topology/ConnectedComponent.lean#L25-L40
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Topology/ConnectedComponent.lean#L25-L40

module
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch

theorem Besicovitch.IsPreconnected.preimage_subtype_of_subset {X : Type*} [TopologicalSpace X]
    {A Q : Set X} (hA : IsPreconnected A) (hAQ : A ⊆ Q) :
    IsPreconnected ((↑) ⁻¹' A : Set Q) := by sorry
