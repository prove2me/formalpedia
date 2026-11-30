-- Prove2me | Theorems.hex_d7.hex_b4.Thm_Gleason_flip_q
-- name    : Gleason.flip_q
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:09:12.679903+00:00
-- url     : https://prove2.me/theorems/d7b419a9-c336-4cf0-9e31-e256025dcf08
-- title:
--   Gleason: flip q
-- statement:
--   The reflection in `q^⊥` preserves `h`: it is the reflection in `r^⊥` composed with the
--   half-turn about `p`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L453-L459
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L453-L459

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

theorem Gleason.flip_q (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) : h (reflect q s) = h s := by sorry
