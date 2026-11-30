-- Prove2me | Theorems.hex_85.hex_d9.Thm_CirclePackingConstants_card_le_of_integer_box_strip
-- name    : CirclePackingConstants.card_le_of_integer_box_strip
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:19:14.990135+00:00
-- url     : https://prove2.me/theorems/85d9c985-6600-5883-8409-23d597b7ee68
-- title:
--   An integer box separation test bounds occupancy in a narrow strip
-- statement:
--   Suppose finitely many labeled integer points lie in the rectangle from left to right and bottom to top. For every distinct pair, suppose $(|\Delta x|+1)^2+(|\Delta y|+1)^2$ exceeds $T^2$. If the width is $w$ and $d$ is a positive integer with $(w+1)^2+d^2\le T^2$, then the rectangle contains at most $1+\lfloor(\mathrm{top}-\mathrm{bottom})/d\rfloor$ labels. This gives an exact occupancy constraint for finite circle-packing certificates.
-- source:
--   Elementary projection bound for the finite square-packing certificate https://prove2.me/theorems/72cc6f58-4399-4e21-a64d-d038e84a3afd

import Mathlib

theorem CirclePackingConstants.card_le_of_integer_box_strip {ι : Type} (s : Finset ι)
    (x y : ι → ℕ) (left right bottom top d threshold : ℕ) (hd : 0 < d)
    (hx : ∀ i ∈ s, left ≤ x i ∧ x i ≤ right)
    (hy : ∀ i ∈ s, bottom ≤ y i ∧ y i ≤ top)
    (hcut : (((right - left : ℕ) : ℤ) + 1) ^ 2 + (d : ℤ) ^ 2 ≤ (threshold : ℤ) ^ 2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (threshold : ℤ) ^ 2 < (|(x i : ℤ) - x j| + 1) ^ 2 + (|(y i : ℤ) - y j| + 1) ^ 2) :
    s.card ≤ (top - bottom) / d + 1 := by sorry
