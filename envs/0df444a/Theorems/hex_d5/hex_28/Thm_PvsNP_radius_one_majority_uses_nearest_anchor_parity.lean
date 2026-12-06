-- Prove2me | Theorems.hex_d5.hex_28.Thm_PvsNP_radius_one_majority_uses_nearest_anchor_parity
-- name    : PvsNP.radius_one_majority_uses_nearest_anchor_parity
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:48.627365+00:00
-- url     : https://prove2.me/theorems/d5283d95-2dff-5331-877a-2aff0810860a
-- title:
--   Nearest equal pair determines a majority automaton point
-- statement:
--   Update every integer site with the majority of its two neighbors and itself. An anchor is a site whose initial bit agrees with an adjacent site. If the closest anchor is at distance d, the target bit at time t is its initial bit flipped by the parity of min(t,d). On a line with no anchors, its bit flips by the parity of t.
-- source:
--   Exact point formula for the radius-one majority cellular automaton. The persistence of equal pairs is discussed in Predicting Cellular Automata, Section 3.1.

import Mathlib

theorem PvsNP.radius_one_majority_uses_nearest_anchor_parity (initial : ℤ → Bool) (t : ℕ) (x : ℤ) :
    let step := fun (row : ℤ → Bool) (i : ℤ) =>
      let left := row (i - 1)
      let center := row i
      let right := row (i + 1)
      (left && center) || (left && right) || (center && right)
    let anchor := fun y : ℤ => initial (y - 1) = initial y ∨ initial (y + 1) = initial y
    let within := fun (y : ℤ) (radius : ℕ) => -(radius : ℤ) ≤ y - x ∧ y - x ≤ (radius : ℤ)
    let answer := ((step^[t]) initial) x
    ((∀ y, ¬ anchor y) → answer = if t % 2 = 0 then initial x else !initial x) ∧
    (∀ d : ℕ, (∃ y, anchor y ∧ within y d) →
      (∀ k < d, ¬ ∃ y, anchor y ∧ within y k) →
        answer = if (min t d) % 2 = 0 then initial x else !initial x) := by sorry
