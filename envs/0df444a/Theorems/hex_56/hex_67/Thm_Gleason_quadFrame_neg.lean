-- Prove2me | Theorems.hex_56.hex_67.Thm_Gleason_quadFrame_neg
-- name    : Gleason.quadFrame_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:24:12.004426+00:00
-- url     : https://prove2.me/theorems/56672594-fdc6-53ab-8ac6-89a3e76c4858
-- title:
--   Gleason: quad Frame neg
-- statement:
--   The Gleason construction uses the quad Frame neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L271-L273
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L271-L273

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
omit F

theorem Gleason.quadFrame_neg (s : EuclideanSpace ℝ (Fin 3)) :
    quadFrame M α m p q r (-s) = quadFrame M α m p q r s := by sorry
