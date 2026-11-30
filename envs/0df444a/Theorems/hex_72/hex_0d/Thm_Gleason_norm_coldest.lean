-- Prove2me | Theorems.hex_72.hex_0d.Thm_Gleason_norm_coldest
-- name    : Gleason.norm_coldest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:03:10.430212+00:00
-- url     : https://prove2.me/theorems/720d0e68-5ca2-4e92-86ae-94ea7a5bbdea
-- title:
--   Gleason: norm coldest
-- statement:
--   The Gleason construction uses the norm coldest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L109-L112
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L109-L112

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

theorem Gleason.norm_coldest (hp : ‖p‖ = 1) (hs : s ∈ northern p) (hsp : s ≠ p) :
    ‖coldest p s‖ = 1 := by sorry
