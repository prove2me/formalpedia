-- Prove2me | Theorems.hex_8f.hex_bb.Thm_Gleason_norm_rot
-- name    : Gleason.norm_rot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:45:28.414852+00:00
-- url     : https://prove2.me/theorems/8fbbbcc6-dc95-5a31-a1fd-745866fcc2b9
-- title:
--   Gleason: norm rot
-- statement:
--   The Gleason construction uses the norm rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L93-L95
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L93-L95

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

theorem Gleason.norm_rot {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : ‖rot p s‖ = 1 := by sorry
