-- Prove2me | Theorems.hex_87.hex_8c.Thm_Gleason_symmetrise_pole
-- name    : Gleason.symmetrise_pole
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:46:19.43774+00:00
-- url     : https://prove2.me/theorems/878ca2a8-aa17-4148-9852-5672993958fd
-- title:
--   Gleason: symmetrise pole
-- statement:
--   The Gleason construction uses the symmetrise pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L149-L150
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L149-L150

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
variable {p : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W m M : ℝ}

theorem Gleason.symmetrise_pole (hp : ‖p‖ = 1) : symmetrise p g p = 2 * g p := by sorry
