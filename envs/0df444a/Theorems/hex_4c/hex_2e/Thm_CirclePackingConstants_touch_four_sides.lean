-- Prove2me | Theorems.hex_4c.hex_2e.Thm_CirclePackingConstants_touch_four_sides
-- name    : CirclePackingConstants.touch_four_sides
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:10:11.972768+00:00
-- url     : https://prove2.me/theorems/4c2ecbc2-e884-41f0-967e-de93446d193e
-- title:
--   A finite square configuration can be expanded to touch all four sides
-- statement:
--   Let $n\ge2$ and let $p_1,\ldots,p_n$ be labeled points of the unit square. There are labeled points $q_1,\ldots,q_n$ in the same square such that each side contains at least one of the $q_i$ and $\|p_i-p_j\|^2\le\|q_i-q_j\|^2$ for every pair of labels.
--
--   Consequently an upper bound on the minimum pairwise distance for configurations touching all four sides gives the same upper bound without that restriction. This normalization applies to every finite square-packing problem.
-- source:
--   Elementary coordinate rescaling. Used in the Prove2Me circle-packing mission, https://prove2.me/theorems/147bdcc6-cfea-4ca8-99dc-9cfc2e63bded.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
open CirclePackingConstants

theorem CirclePackingConstants.touch_four_sides (n : ℕ) (hn : 2 ≤ n)
    (p : Fin n → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ q : Fin n → Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      ∀ i j, sqDist (p i) (p j) ≤ sqDist (q i) (q j) := by sorry
