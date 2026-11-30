-- Prove2me | Theorems.hex_84.hex_d6.Thm_Gleason_Frame_hqq
-- name    : Gleason.Frame.hqq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:57:23.253785+00:00
-- url     : https://prove2.me/theorems/84d623ea-d32f-4903-ae37-799f58b457b6
-- title:
--   Frame: hqq
-- statement:
--   The Frame construction uses the hqq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L114-L114
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L114-L114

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

theorem Gleason.Frame.hqq : ⟪q, q⟫_ℝ = 1 := by sorry
