-- Prove2me | Theorems.hex_d6.hex_0d.Thm_Gleason_quadFrame_le
-- name    : Gleason.quadFrame_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:26:43.493999+00:00
-- url     : https://prove2.me/theorems/d60d233b-1416-45a5-a77f-6b468c42a778
-- title:
--   Gleason: quad Frame le
-- statement:
--   The Gleason construction uses the quad Frame le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L298-L307
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L298-L307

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

theorem Gleason.quadFrame_le (hM : M ≤ W) (hα : α ≤ W) (hm : m ≤ W) (s : EuclideanSpace ℝ (Fin 3))
    (hs : ‖s‖ = 1) : quadFrame M α m p q r s ≤ W := by sorry
