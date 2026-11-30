-- Prove2me | Theorems.hex_73.hex_f5.Thm_CirclePackingConstants_thirty_six_regular_eighth_tiles_localize
-- name    : CirclePackingConstants.thirty_six_regular_eighth_tiles_localize
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:58:43.903896+00:00
-- url     : https://prove2.me/theorems/73f52466-55fc-5f83-ae2b-78f8b5e7d4d2
-- title:
--   Rigidity of the regular 36-point occupancy pattern on the eighth-grid tiling
-- statement:
--   On the integer mesh of side 7680, consider 36 labels occupying the Cartesian product of the six eighth-width tiles indexed 0, 1, 3, 4, 6, 7. Assume that every distinct pair passes the relaxed squared distance threshold, allowing one mesh unit of outward error on each axis. Then each label lies strictly within 128 mesh units in each coordinate of its corresponding regular lattice vertex. This is the local part of the 36-circle finite localization certificate at resolution 128.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

theorem CirclePackingConstants.thirty_six_regular_eighth_tiles_localize
    (q : Fin 6 → Fin 6 → ℤ × ℤ)
    (hbox : ∀ a b : Fin 6,
      960 * ((3 * a.val / 2 : ℕ) : ℤ) ≤ (q a b).1 ∧
      (q a b).1 ≤ 960 * (((3 * a.val / 2 : ℕ) : ℤ) + 1) ∧
      960 * ((3 * b.val / 2 : ℕ) : ℤ) ≤ (q a b).2 ∧
      (q a b).2 ≤ 960 * (((3 * b.val / 2 : ℕ) : ℤ) + 1))
    (hsep : ∀ a b c d : Fin 6, a ≠ c ∨ b ≠ d →
      (1536 : ℤ)^2 < (|(q a b).1 - (q c d).1|+1)^2 +
        (|(q a b).2 - (q c d).2|+1)^2) :
    ∀ a b : Fin 6, |(q a b).1 - 1536 * a.val| < 128 ∧
      |(q a b).2 - 1536 * b.val| < 128 := by sorry
