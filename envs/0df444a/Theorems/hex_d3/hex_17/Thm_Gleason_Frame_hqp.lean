-- Prove2me | Theorems.hex_d3.hex_17.Thm_Gleason_Frame_hqp
-- name    : Gleason.Frame.hqp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:01:04.325591+00:00
-- url     : https://prove2.me/theorems/d3179133-d849-5369-a4c8-9f84f5e0cd2b
-- title:
--   Frame: hqp
-- statement:
--   The Frame construction uses the hqp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L108-L108
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L108-L108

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

theorem Gleason.Frame.hqp : ⟪q, p⟫_ℝ = 0 := by sorry
