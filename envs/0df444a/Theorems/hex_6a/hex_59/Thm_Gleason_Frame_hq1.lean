-- Prove2me | Theorems.hex_6a.hex_59.Thm_Gleason_Frame_hq1
-- name    : Gleason.Frame.hq1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:55.890934+00:00
-- url     : https://prove2.me/theorems/6a590d4d-ecb3-5ce0-8b78-b23328996722
-- title:
--   Frame: hq1
-- statement:
--   The Frame construction uses the hq1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L102-L102
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L102-L102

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

theorem Gleason.Frame.hq1 : ‖q‖ = 1 := by sorry
