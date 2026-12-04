-- Prove2me | Theorems.hex_b9.hex_d8.Thm_DynStrings_Supplement_bounded_wordram_gap_distribution
-- name    : DynStrings.Supplement.bounded_wordram_gap_distribution
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T21:28:56.229146+00:00
-- url     : https://prove2.me/theorems/b9d80600-bb5b-5a7b-bff3-ddbda503dcf7
-- title:
--   Bounded-word gap sampling and order domination
-- statement:
--   A single bounded draw can return a gap or declare an exception. Every gap has the same number of preimages. The exceptional set has size equal to the remainder. A mixture that is uniform on the nonexceptional suborder and charges each prescribed set of live exceptions by its per-element failure bound has order probability at most the uniform probability times exp(n² ε). Twelve words suffice to bound the sum of the distortion exponents over up to 20w rounds, provided each snapshot round has at most 2^(2w) entries and each birth has at most three times that many candidate gaps.
-- source:
--   Auxiliary to Lemma 7.4 and Theorem 6.1, Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Mathlib
open scoped BigOperators

theorem DynStrings.Supplement.bounded_wordram_gap_distribution :
    (∀ (M k : ℕ) (_ : 0 < k) (g : Fin k),
      ((Finset.univ : Finset (Fin M)).filter
        fun u => u.val < (M / k) * k ∧ u.val % k = g.val).card = M / k) ∧
    (∀ M k : ℕ,
      ((Finset.univ : Finset (Fin M)).filter fun u => M / k * k ≤ u.val).card = M % k) ∧
    (∀ (α : Type) [DecidableEq α] (S : Finset α) (ε : ℝ), 0 ≤ ε →
      ∀ mass : Finset α → ℝ,
        (∀ B ∈ S.powerset, mass B ≤ ε ^ B.card / ((S.card - B.card).factorial : ℝ)) →
        (∑ B ∈ S.powerset, mass B) ≤
          Real.exp ((S.card : ℝ) ^ 2 * ε) / (S.card.factorial : ℝ)) ∧
    (∀ (w : ℕ), 2 ≤ w → ∀ sizes : List ℕ,
      sizes.length ≤ 20 * w → (∀ n ∈ sizes, n ≤ (2 ^ w) ^ 2) →
      (sizes.map fun n => (n : ℝ) ^ 2 * (3 * (2 ^ w : ℝ) ^ 2 / (2 ^ w : ℝ) ^ 12)).sum ≤ 1) := by sorry
