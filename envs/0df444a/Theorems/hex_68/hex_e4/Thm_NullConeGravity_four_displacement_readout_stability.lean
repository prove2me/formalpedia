-- Prove2me | Theorems.hex_68.hex_e4.Thm_NullConeGravity_four_displacement_readout_stability
-- name    : NullConeGravity.four_displacement_readout_stability
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T00:51:14.492043+00:00
-- url     : https://prove2.me/theorems/68e4ab33-1941-5d63-b3a3-f3bc549ce09c
-- title:
--   Four-displacement readout stability on the reference columns
-- statement:
--   For two products of four unitaries, the difference of their expectations on two vectors is bounded by the change in the input and four displacement errors on the second vector and its successive reference images.
-- source:
--   https://arxiv.org/html/2611.34924v1#S4.E20

import Mathlib

open Filter
open scoped Topology InnerProductSpace

theorem NullConeGravity.four_displacement_readout_stability {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C D E F G J : H ≃ₗᵢ[ℂ] H) (x y : H) :
    ‖inner ℂ x (A (B (C (D x)))) - inner ℂ y (E (F (G (J y))))‖ ≤
      (‖x‖ + ‖y‖) * ‖x - y‖ + ‖y‖ *
        (‖D y - J y‖ + ‖C (J y) - G (J y)‖ +
          ‖B (G (J y)) - F (G (J y))‖ +
          ‖A (F (G (J y))) - E (F (G (J y)))‖) := by
  sorry
