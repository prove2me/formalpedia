-- Prove2me | Theorems.hex_c8.hex_b9.Thm_Gleason_latitude_self
-- name    : Gleason.latitude_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:02:04.982932+00:00
-- url     : https://prove2.me/theorems/c8b91be7-ed26-4fb4-859b-abf3b95aef22
-- title:
--   Gleason: latitude self
-- statement:
--   The Gleason construction uses the latitude self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L73-L74
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L73-L74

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

theorem Gleason.latitude_self (hp : ‖p‖ = 1) : latitude p p = 1 := by sorry
