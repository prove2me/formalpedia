-- Prove2me | Theorems.hex_85.hex_6c.Thm_Gleason_Frame_inner_r_rot_p
-- name    : Gleason.Frame.inner_r_rot_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:52:52.86581+00:00
-- url     : https://prove2.me/theorems/856c1842-65bb-419e-9344-d6ca379a3764
-- title:
--   Frame: inner r rot p
-- statement:
--   The Frame construction uses the inner r rot p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L165-L167
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L165-L167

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

theorem Gleason.Frame.inner_r_rot_p (s : EuclideanSpace ℝ (Fin 3)) : ⟪r, rot p s⟫_ℝ = ⟪q, s⟫_ℝ := by sorry
