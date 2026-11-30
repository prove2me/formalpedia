-- Prove2me | Theorems.hex_4b.hex_bf.Thm_Gleason_eq_pole_of_latitude_eq_one
-- name    : Gleason.eq_pole_of_latitude_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:02:21.972043+00:00
-- url     : https://prove2.me/theorems/4bbf36af-a975-4cc7-966f-961ce6906a38
-- title:
--   Gleason: eq pole of latitude eq one
-- statement:
--   The only point of the northern hemisphere at latitude `1` is the pole.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L83-L92
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L83-L92

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p s : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.eq_pole_of_latitude_eq_one (hp : ‖p‖ = 1) (hs : s ∈ northern p)
    (hl : latitude p s = 1) : s = p := by sorry
