-- Prove2me | Theorems.hex_d5.hex_10.Thm_Gleason_eq_of_clusterPt_of_tendsto
-- name    : Gleason.eq_of_clusterPt_of_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:18:32.464891+00:00
-- url     : https://prove2.me/theorems/d51001a4-efe8-4ffe-9b35-889e1e622b9f
-- title:
--   Gleason: eq of cluster Pt of tendsto
-- statement:
--   In a Hausdorff space, a cluster point of a convergent filter is its limit.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L350-L353
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L350-L353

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

theorem Gleason.eq_of_clusterPt_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*}
    {l : Filter ι} {u : ι → X} {x y : X} (hx : ClusterPt x (map u l))
    (hy : Tendsto u l (𝓝 y)) : x = y := by sorry
