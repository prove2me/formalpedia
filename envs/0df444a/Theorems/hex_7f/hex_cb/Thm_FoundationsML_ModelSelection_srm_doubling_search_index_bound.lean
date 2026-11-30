-- Prove2me | Theorems.hex_7f.hex_cb.Thm_FoundationsML_ModelSelection_srm_doubling_search_index_bound
-- name    : FoundationsML.ModelSelection.srm_doubling_search_index_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:26.512867+00:00
-- url     : https://prove2.me/theorems/7fcbd3f8-be57-4645-803c-e5d2c28fffec
-- title:
--   SRM index search by doubling: $2^{n-1}<k^*\le2^n$, $O(\log k^*)$ ERM computations
-- statement:
--   Doubling search finds the SRM index with $O(\log k^*)$ ERM computations (Section 4.3).
--
--   The book observes that in SRM, once a stopping condition holds at some index (for instance, the empirical error can no longer be improved), larger indices need not be inspected. The minimizing index $k^*$ can then be located by first probing the exponentially growing indices $2^n$ and then running a binary search. The overall number of ERM computations is $O(\log k^*)$.
--
--   Let $p$ be a predicate on indices $\mathbb N$ that is upward closed: if $p(a)$ holds and $a\le b$, then $p(b)$ holds. Let $k^*$ be its least true index, i.e. $p(k^*)$ holds and $p(j)$ fails for all $j<k^*$. Then there is an $n\in\mathbb N$ such that:
--
--   1. $p(2^n)$ holds, and $p(2^j)$ fails for every $j<n$, so the doubling phase stops after probing $2^0,2^1,\dots,2^n$;
--   2. $n=0$ or $2^{n-1}<k^*$, and $k^*\le 2^n$, so $k^*$ lies in the bracket $(2^{n-1},2^n]$ of length $2^{n-1}$;
--   3. $n\le\lfloor\log_2k^*\rfloor+1$;
--   4. $n+(n-1)\le 2\lfloor\log_2k^*\rfloor+1$.
--
--   A binary search over a bracket of $2^{n-1}$ consecutive indices needs $n-1$ halvings. Item 4 therefore bounds the total number of probes (each one ERM computation) by $2\log_2k^*+1=O(\log k^*)$, as claimed in the book.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, remark after Theorem 4.2 on finding k_max and k* by doubling and binary search (pp. 67-68)

import Mathlib

namespace FoundationsML.ModelSelection

/-- Index search for SRM by doubling (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.3, pp. 67–68): for an upward-closed stopping condition `p` on
indices whose least true index is `k*`, the first `n` with `p (2^n)` satisfies
`2^(n−1) < k* ≤ 2^n` and `n ≤ log₂ k* + 1`; so the doubling phase uses `n` probes, the binary
search over the bracket `(2^(n−1), 2^n]` uses `n − 1` more, and in total `O(log k*)` probes
(ERM computations) suffice. -/
theorem srm_doubling_search_index_bound (p : ℕ → Prop) (hp : ∀ a b : ℕ, a ≤ b → p a → p b) (k : ℕ)
    (hpk : p k) (hmin : ∀ j : ℕ, j < k → ¬ p j) :
    ∃ n : ℕ, p (2 ^ n) ∧ (∀ j : ℕ, j < n → ¬ p (2 ^ j)) ∧ (n = 0 ∨ 2 ^ (n - 1) < k) ∧
      k ≤ 2 ^ n ∧ n ≤ Nat.log 2 k + 1 ∧ n + (n - 1) ≤ 2 * Nat.log 2 k + 1 := by sorry

end FoundationsML.ModelSelection
