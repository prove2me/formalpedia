-- Prove2me | Theorems.hex_56.hex_6b.Thm_LefebvreLemmas_geo_sum_inversions_perm
-- name    : LefebvreLemmas.geo_sum_inversions_perm
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:04.603727+00:00
-- url     : https://prove2.me/theorems/566b1b3b-27dc-55b6-bc5e-c3a9a4139d4e
-- title:
--   Expected inversions perm
-- statement:
--   For every $n\ge0$,
--   $$\sum_{\sigma\in S_n}\#\{(i,j): i<j,\ \sigma(j)<\sigma(i)\}=n!\cdot\frac{n(n-1)}4 ,$$
--   so the expected number of inversions of a uniformly random permutation of $[n]$ is $\binom n2/2$. (Composing with the order-reversing map exchanges inversions and non-inversions.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (e.g. D. E. Knuth, The Art of Computer Programming, Vol. 3, Section 5.1.1, average number of inversions; cited from memory).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- The total number of inversions over all permutations of `Fin n` is `n! · n(n-1)/4` (stated as `4 · ∑ = n! · n(n-1)`): a uniformly random permutation has on average `n(n-1)/4` inversions. -/
theorem geo_sum_inversions_perm (n : ℕ) :
    4 * ∑ σ : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)).card =
      n.factorial * (n * (n - 1)) := by
  sorry

end LefebvreLemmas
