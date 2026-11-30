-- Prove2me | Theorems.hex_87.hex_a1.Thm_Gleason_quadFrame_add_rot_p
-- name    : Gleason.quadFrame_add_rot_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:24:14.718694+00:00
-- url     : https://prove2.me/theorems/87a1b72a-ad00-5a40-aa63-2117565a137c
-- title:
--   Gleason: quad Frame add rot p
-- statement:
--   The pole identity for the quadratic form at `p`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L276-L282
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L276-L282

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {M α m W : ℝ}
include F

theorem Gleason.quadFrame_add_rot_p (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) :
    quadFrame M α m p q r s + quadFrame M α m p q r (rot p s)
      = (α + m) + (2 * M - (α + m)) * latitude p s := by sorry
