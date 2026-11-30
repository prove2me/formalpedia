-- Prove2me | Theorems.hex_68.hex_83.Thm_Gleason_Frame_hpp
-- name    : Gleason.Frame.hpp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:52:40.618663+00:00
-- url     : https://prove2.me/theorems/6883221b-aee4-5d8a-973c-33f91256c5d1
-- title:
--   Frame: hpp
-- statement:
--   The Frame construction uses the hpp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L112-L112
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L112-L112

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

theorem Gleason.Frame.hpp : ⟪p, p⟫_ℝ = 1 := by sorry
