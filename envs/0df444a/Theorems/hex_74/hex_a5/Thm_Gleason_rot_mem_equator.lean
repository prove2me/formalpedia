-- Prove2me | Theorems.hex_74.hex_a5.Thm_Gleason_rot_mem_equator
-- name    : Gleason.rot_mem_equator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:13:45.117236+00:00
-- url     : https://prove2.me/theorems/74a55c8e-3326-42d5-a4f8-ee0a83c19e9c
-- title:
--   Gleason: rot mem equator
-- statement:
--   The Gleason construction uses the rot mem equator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L101-L105
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L101-L105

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
variable {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1)
include hp

theorem Gleason.rot_mem_equator {e : EuclideanSpace ℝ (Fin 3)} (he : e ∈ equator p) :
    rot p e ∈ equator p := by sorry
