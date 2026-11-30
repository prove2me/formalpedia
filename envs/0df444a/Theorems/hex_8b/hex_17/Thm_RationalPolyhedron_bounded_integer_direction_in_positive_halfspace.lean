-- Prove2me | Theorems.hex_8b.hex_17.Thm_RationalPolyhedron_bounded_integer_direction_in_positive_halfspace
-- name    : RationalPolyhedron.bounded_integer_direction_in_positive_halfspace
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:11:15.631801+00:00
-- url     : https://prove2.me/theorems/8b17a27c-20b3-4399-b528-bac9ed2d2bd9
-- title:
--   Bounded integer witness for a positive objective on a rational polyhedral cone
-- statement:
--   If a homogeneous finite system with integral coefficients of absolute value at most C admits a real vector on which an arbitrary real linear functional is strictly positive, it admits such an integer vector with every coordinate bounded by n! Cⁿ. The bound is independent of the number of input rows and of the real objective.
-- source:
--   Cramer's rule and bounded dual cones, used in the strong separation reduction in HMBinPacking Lemma 6.

import Mathlib

namespace RationalPolyhedron

theorem bounded_integer_direction_in_positive_halfspace {ι : Type} [Fintype ι] {n : ℕ} (A : ι → Fin n → ℤ)
    (C : ℕ) (hC : 0 < C) (hA : ∀ i j, |A i j| ≤ (C : ℤ))
    (w : Fin n → ℝ)
    (hx : ∃ x : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ 0) ∧ 0 < ∑ j, w j * x j) :
    ∃ u : Fin n → ℤ, (∀ j, |u j| ≤ (n.factorial : ℤ) * (C : ℤ)^n) ∧
      (∀ i, ∑ j, (A i j : ℝ) * (u j : ℝ) ≤ 0) ∧ 0 < ∑ j, w j * (u j : ℝ) := by sorry

end RationalPolyhedron
