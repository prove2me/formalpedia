-- Prove2me | Theorems.hex_86.hex_ba.Thm_Gleason_rot_pole
-- name    : Gleason.rot_pole
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:12:42.607959+00:00
-- url     : https://prove2.me/theorems/86bab75d-4ad9-5304-a615-2b4909d1f8e0
-- title:
--   Gleason: rot pole
-- statement:
--   The Gleason construction uses the rot pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L97-L99
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L97-L99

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

theorem Gleason.rot_pole : rot p p = p := by sorry
