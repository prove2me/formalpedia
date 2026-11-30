-- Prove2me | Theorems.hex_97.hex_ae.Thm_Gleason_latitude_nonneg
-- name    : Gleason.latitude_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:31:12.793402+00:00
-- url     : https://prove2.me/theorems/97ae4cad-cb02-4c52-8c38-b508942cd803
-- title:
--   Gleason: latitude nonneg
-- statement:
--   The Gleason construction uses the latitude nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L65-L65
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L65-L65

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

theorem Gleason.latitude_nonneg (p s : EuclideanSpace ℝ (Fin 3)) : 0 ≤ latitude p s := by sorry
