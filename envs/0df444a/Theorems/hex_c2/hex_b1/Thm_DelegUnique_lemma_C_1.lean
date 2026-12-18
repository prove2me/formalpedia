-- Prove2me | Theorems.hex_c2.hex_b1.Thm_DelegUnique_lemma_C_1
-- name    : DelegUnique.lemma_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:37.054801+00:00
-- url     : https://prove2.me/theorems/c2b1be12-d413-5488-8903-01498e16c0b8
-- title:
--   Lemma C.1 — ∏ k_i ≤ 1 + ∑ k_i with all k_i ≥ 2 forces m ≤ 2 and {2,2} or {2,3}
-- statement:
--   Let $k_1, \dots, k_m$ be integers with $k_i \ge 2$. If $\prod_{i=1}^m k_i \le 1 + \sum_{i=1}^m k_i$, then $m \le 2$, and if $m = 2$ then $\{k_1, k_2\}$ is $\{2,2\}$ or $\{2,3\}$.
--
--   Differences from the source:
--   - encoding: integers k_1, …, k_m ≥ 2 → k : Fin m → ℕ with 2 ≤ k i; reason: indices 0, …, m − 1; the values are at least 2, so natural numbers suffice
--   - encoding: if m = 2 then {k_1, k_2} ∈ {{2,2},{2,3}} → for any two distinct indices i ≠ j, (k i, k j) ∈ {(2,2), (2,3), (3,2)}; reason: since m ≤ 2, two distinct indices exist exactly when m = 2; the unordered pair is written as ordered alternatives
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Lemma C.1, p. 39

import Mathlib

namespace DelegUnique

/-- **Lemma C.1** (arXiv:2602.21470v1, p. 39). Let `k_1, …, k_m ≥ 2` be integers with
`∏_{i=1}^m k_i ≤ 1 + ∑_{i=1}^m k_i`. Then `m ≤ 2`, and if `m = 2` then `{k_1, k_2}` is `{2, 2}` or
`{2, 3}` (stated for any two distinct indices). -/
theorem lemma_C_1 (m : ℕ) (k : Fin m → ℕ) (hk : ∀ i, 2 ≤ k i)
    (h : ∏ i, k i ≤ 1 + ∑ i, k i) :
    m ≤ 2 ∧ ∀ i j : Fin m, i ≠ j →
      (k i = 2 ∧ k j = 2) ∨ (k i = 2 ∧ k j = 3) ∨ (k i = 3 ∧ k j = 2) := by sorry

end DelegUnique
