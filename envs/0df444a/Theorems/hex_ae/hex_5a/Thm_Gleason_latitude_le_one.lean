-- Prove2me | Theorems.hex_ae.hex_5a.Thm_Gleason_latitude_le_one
-- name    : Gleason.latitude_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:26:40.018796+00:00
-- url     : https://prove2.me/theorems/ae5a0df3-e58a-45b2-908b-c6fe5783b3ea
-- title:
--   Gleason: latitude le one
-- statement:
--   The Gleason construction uses the latitude le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L67-L71
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L67-L71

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

theorem Gleason.latitude_le_one (hp : ‖p‖ = 1) (hs : ‖s‖ = 1) : latitude p s ≤ 1 := by sorry
