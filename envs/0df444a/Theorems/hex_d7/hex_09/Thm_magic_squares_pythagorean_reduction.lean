-- Prove2me | Theorems.hex_d7.hex_09.Thm_magic_squares_pythagorean_reduction
-- name    : magic_squares_pythagorean_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T13:16:55.730507+00:00
-- url     : https://prove2.me/theorems/d709129e-363a-57a8-a0bd-fadca1c35e74
-- title:
--   Primitive Pythagorean reduction for 3x3 magic square of squares
-- statement:
--   Reduces the existence of a 3x3 magic square of distinct positive squares to finding four primitive Pythagorean triples with square hypotenuses whose scaled legs satisfy d0 + d1 = d2 and d0 + d3 = d1.

import Mathlib

theorem magic_squares_pythagorean_reduction
    (classify : ∀ c d : ℕ, d < c ^ 2 →
      (IsSquare (c ^ 2 - d) ∧ IsSquare (c ^ 2 + d) ↔
        ∃ k z x y : ℕ, c = k * z ∧ d = k ^ 2 * x ∧
          x.Coprime y ∧ Odd y ∧ x ^ 2 + y ^ 2 = z ^ 4))
    (h2 : ∃ z x y : Fin 4 → ℕ,
      (∀ i, 0 < z i ∧ (x i).Coprime (y i) ∧ Odd (y i) ∧
        x i ^ 2 + y i ^ 2 = z i ^ 4) ∧
      let c := Finset.univ.lcm z
      let d := fun i => (c / z i) ^ 2 * x i
      0 < d 0 ∧ d 0 < d 1 ∧ d 1 ≠ 2 * d 0 ∧
        d 0 + d 1 = d 2 ∧ d 0 + d 3 = d 1) :
    ∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ,
       m.Injective2 ∧
       (∀ i j, 0 < (m i j) ∧ IsSquare (m i j)) ∧
       (∀ i, ∑ j, m i j = t) ∧
       (∀ j, ∑ i, m i j = t) ∧
       m 0 0 + m 1 1 + m 2 2 = t ∧
       m 0 2 + m 1 1 + m 2 0 = t := by sorry
