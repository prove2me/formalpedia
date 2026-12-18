-- Prove2me | Theorems.hex_a0.hex_76.Thm_MetricTSP_bounded_integer_subtour
-- name    : MetricTSP.bounded_integer_subtour
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-17T23:00:07.25472+00:00
-- url     : https://prove2.me/theorems/a07603b9-bf54-5459-8504-5439db9a3a8b
-- title:
--   Bounded integer certificate inequality for the subtour relaxation
-- statement:
--   Let n ≥ 3 and let p and d be positive integers at most (n²)!. Let C be a symmetric nonnegative integer cost matrix with zero diagonal satisfying triangle inequalities and Cᵢⱼ ≤ p. Suppose every Hamiltonian tour costs at least p. Let X be the symmetric multiplicity matrix of a loopless 2d-regular multigraph on the same cities, with every multiplicity at most d and every nontrivial cut of size at least 2d. Prove that twice the ordered sum of Cᵢⱼ Xᵢⱼ over all i,j is at least 3pd. This is an open integer formulation of the four-thirds bound with finitely many cases per n.
-- source:
--   Derived formulation for MetricTSP.four_thirds_conjecture (Goemans, 1995, https://doi.org/10.1007/BF01585563). Related vertex enumeration approach at https://arxiv.org/abs/2603.12995. The factorial bounds are part of this reduction.

import Mathlib

namespace MetricTSP

theorem bounded_integer_subtour (n : ℕ) (hn : 3 ≤ n) (p d : ℕ)
    (hp : 0 < p) (hd : 0 < d) (hpB : p ≤ (n*n).factorial) (hdB : d ≤ (n*n).factorial)
    (C X : Fin n → Fin n → ℕ)
    (hC : (∀ i j, C i j ≤ p) ∧ (∀ i j, C i j = C j i) ∧ (∀ i, C i i = 0) ∧
      (∀ i j k, C i k ≤ C i j + C j k))
    (ht : ∀ π : Equiv.Perm (Fin n), p ≤ ∑ i, C (π i) (π (finRotate n i)))
    (hX : (∀ i j, X i j ≤ d) ∧ (∀ i j, X i j = X j i) ∧ (∀ i, X i i = 0) ∧
      (∀ i, ∑ j, X i j = 2*d) ∧
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        2*d ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, X i j)) :
    3*p*d ≤ 2*∑ i, ∑ j, C i j * X i j := by sorry

end MetricTSP
