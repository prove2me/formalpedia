-- Prove2me | Theorems.hex_65.hex_5c.Thm_Gleason_vanish_p_eq_q
-- name    : Gleason.vanish_p_eq_q
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:29:08.070875+00:00
-- url     : https://prove2.me/theorems/655ca0c8-b514-45b7-a60e-26a98163b008
-- title:
--   Gleason: vanish p eq q
-- statement:
--   `h` vanishes on the great circle `⟪p, s⟫ = ⟪q, s⟫`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L462-L471
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L462-L471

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

theorem Gleason.vanish_p_eq_q (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1)
    (hpq : ⟪p, s⟫_ℝ = ⟪q, s⟫_ℝ) : h s = 0 := by sorry
