-- Prove2me | Theorems.hex_9c.hex_35.Thm_Gleason_Frame_cross_p_r
-- name    : Gleason.Frame.cross_p_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:19:51.162434+00:00
-- url     : https://prove2.me/theorems/9c357e8c-04d4-5775-829f-8b8dbc600193
-- title:
--   Frame: cross p r
-- statement:
--   The Frame construction uses the cross p r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L130-L130
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L130-L130

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F

theorem Gleason.Frame.cross_p_r : cross p r = -q := by sorry
