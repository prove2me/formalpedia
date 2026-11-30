-- Prove2me | Theorems.hex_a4.hex_aa.Thm_Gleason_symmetrise_equator
-- name    : Gleason.symmetrise_equator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:47:13.027659+00:00
-- url     : https://prove2.me/theorems/a4aa59a5-c65c-4188-a890-f9444be37024
-- title:
--   Gleason: symmetrise equator
-- statement:
--   **The symmetrisation is constant on the equator** (the four-point identity for the
--   orthonormal pairs `(e, p × e)`).
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L166-L173
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L166-L173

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

theorem Gleason.symmetrise_equator (hg : IsFrameFunction ℝ g W) (hp : ‖p‖ = 1)
    {e e' : EuclideanSpace ℝ (Fin 3)} (he : e ∈ equator p) (he' : e' ∈ equator p) :
    symmetrise p g e = symmetrise p g e' := by sorry
