-- Prove2me | Theorems.hex_d5.hex_98.Thm_Gleason_inner_sq_eq_half_of_vanish
-- name    : Gleason.inner_sq_eq_half_of_vanish
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:27:26.691666+00:00
-- url     : https://prove2.me/theorems/d59849a9-1ef2-4e7b-991d-370dd56614aa
-- title:
--   Gleason: inner sq eq half of vanish
-- statement:
--   **A great circle of zeros sits at latitude `1/2` from the pole of the identity.** If
--   `h s + h (rot p' s) = M'(3⟪p',s⟫² − 1)` on the sphere with `M' ≠ 0`, and `h` vanishes on the
--   great circle with unit normal `n`, then `⟪p', n⟫² = 1/2`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L325-L406
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L325-L406

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.inner_sq_eq_half_of_vanish {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p' n : EuclideanSpace ℝ (Fin 3)} {M' : ℝ} (hp' : ‖p'‖ = 1) (hM' : M' ≠ 0)
    (hid : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 →
      h s + h (rot p' s) = M' * (3 * ⟪p', s⟫_ℝ ^ 2 - 1))
    (hn : ‖n‖ = 1) (hz : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → ⟪n, s⟫_ℝ = 0 → h s = 0) :
    ⟪p', n⟫_ℝ ^ 2 = 1 / 2 := by sorry
