-- Prove2me | Theorems.hex_a5.hex_26.Thm_Gleason_rot_rot_r
-- name    : Gleason.rot_rot_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:28:53.045846+00:00
-- url     : https://prove2.me/theorems/a52644b2-3d5c-51ed-8cfb-6497aebaddce
-- title:
--   Gleason: rot rot r
-- statement:
--   The Gleason construction uses the rot rot r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L431-L435
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L431-L435

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
  (heven : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (-s) = h s)
  (hrotp : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot p s) = -h s)
  (hrotr : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot r s) = -h s)
include F heven hrotp hrotr
omit heven hrotp hrotr

theorem Gleason.rot_rot_r (s : EuclideanSpace ℝ (Fin 3)) :
    rot r (rot r s) = (2 * ⟪r, s⟫_ℝ) • r - s := by sorry
