-- Prove2me | Theorems.hex_a0.hex_6b.Thm_Gleason_vanish_q_eq_neg_r
-- name    : Gleason.vanish_q_eq_neg_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:30:56.444855+00:00
-- url     : https://prove2.me/theorems/a06bd568-0d1a-4500-8284-e6eef01b1a0e
-- title:
--   Gleason: vanish q eq neg r
-- statement:
--   `h` vanishes on the great circle `⟪q, s⟫ = −⟪r, s⟫`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L498-L507
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L498-L507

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

theorem Gleason.vanish_q_eq_neg_r (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1)
    (hqr : ⟪q, s⟫_ℝ = -⟪r, s⟫_ℝ) : h s = 0 := by sorry
