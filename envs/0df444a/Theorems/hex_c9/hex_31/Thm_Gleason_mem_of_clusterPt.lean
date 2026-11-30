-- Prove2me | Theorems.hex_c9.hex_31.Thm_Gleason_mem_of_clusterPt
-- name    : Gleason.mem_of_clusterPt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:18:08.881964+00:00
-- url     : https://prove2.me/theorems/c931b9a8-b2cb-4985-9ca9-00d3f53c1122
-- title:
--   Gleason: mem of cluster Pt
-- statement:
--   A cluster point of a filter supported in a closed set lies in it.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L344-L347
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L344-L347

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.mem_of_clusterPt {X : Type*} [TopologicalSpace X] {F : Filter X} {x : X} {K : Set X}
    (hx : ClusterPt x F) (hK : IsClosed K) (hF : F ≤ 𝓟 K) : x ∈ K := by sorry
