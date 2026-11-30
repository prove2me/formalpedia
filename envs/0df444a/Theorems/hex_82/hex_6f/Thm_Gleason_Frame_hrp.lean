-- Prove2me | Theorems.hex_82.hex_6f.Thm_Gleason_Frame_hrp
-- name    : Gleason.Frame.hrp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:12.75027+00:00
-- url     : https://prove2.me/theorems/826fe60a-7170-4e0d-b051-894c2bf816ed
-- title:
--   Frame: hrp
-- statement:
--   The Frame construction uses the hrp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L100-L100
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L100-L100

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

theorem Gleason.Frame.hrp : ⟪r, p⟫_ℝ = 0 := by sorry
