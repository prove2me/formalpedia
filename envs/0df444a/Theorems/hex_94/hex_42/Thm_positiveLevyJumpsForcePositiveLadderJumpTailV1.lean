-- Prove2me | Theorems.hex_94.hex_42.Thm_positiveLevyJumpsForcePositiveLadderJumpTailV1
-- name    : positiveLevyJumpsForcePositiveLadderJumpTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:47:12.269587+00:00
-- url     : https://prove2.me/theorems/94423b71-126b-591b-b756-07a1d222e826
-- title:
--   Positive Lévy jumps force a positive ascending ladder tail
-- statement:
--   A Lévy measure with positive jumps has positive mass above a strictly positive threshold. Vigon's identity and the positive descending renewal mass on every initial band lower-bound at least one positive ascending jump tail by a positive product.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.8

import Mathlib
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem positiveLevyJumpsForcePositiveLadderJumpTailV1
    (Pi H W : Measure ℝ)
    (hPi : 0 < Pi (Ioi 0))
    (hW : ∀ y : ℝ, 0 < y → 0 < W (Icc 0 y))
    (hV : ∀ y : ℝ, 0 < y →
      H (Ioi y) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W) :
    ∃ y : ℝ, 0 < y ∧ 0 < H (Ioi y) := by sorry
