-- Prove2me | Theorems.hex_73.hex_4b.Thm_MinModulusMission_minimum_cube_blocked_subset_has_outgoing_double
-- name    : MinModulusMission.minimum_cube_blocked_subset_has_outgoing_double
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-15T23:17:52.744247+00:00
-- url     : https://prove2.me/theorems/734be6e3-3d4a-4280-9366-930b147e1251
-- title:
--   A completely blocked minimum-rigid cube subset has an outgoing double
-- statement:
--   Let $z_1,\ldots,z_K$ lie in an abelian group. Suppose the full sum $\sum_i z_i$ has the unique nonnegative integer representation of weight at most $K$: if $\sum_i k_i\le K$ and $\sum_i k_i z_i=\sum_i z_i$, then every $k_i=1$.
--   Let $S$ be a nonempty subset of indices. Suppose every value obtained by duplicating a member of $S$ is again a subset sum:
--   $$\forall i\in S,\quad \sum_{j\in S}z_j+z_i\in\left\{\sum_{j\in T}z_j:T\subseteq\{1,\ldots,K\}\right\}.$$
--   Then some member has an outgoing doubling relation:
--   $$\exists i\in S,\quad 2z_i=0\quad\text{or}\quad\exists b\notin S,\ 2z_i=z_b.$$
--   In particular, if every doubled entry avoids zero and all entries, every nonempty subset has a duplication outside the entire cube. No parity assumption or cyclicity assumption is required. This establishes the existence of individual escapes, without asserting distinct escapes for different subsets or a matching for families of complementary subsets.
-- source:
--   New result, 2026-10-15. Extends the doubling-escape maximum-target argument from anchored validity (one extra coin) to minimum-weight rigidity. No platform theorem dependencies or finite enumeration are used.

import Mathlib
open Finset

theorem MinModulusMission.minimum_cube_blocked_subset_has_outgoing_double (G : Type*) [AddCommGroup G] (K : ℕ) (z : Fin K → G)
    (hfull : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (S : Finset (Fin K)) (hS : S.Nonempty)
    (hblock : ∀ i ∈ S, ∃ T : Finset (Fin K),
      (∑ j ∈ S, z j) + z i = ∑ j ∈ T, z j) :
    ∃ i ∈ S, 2 • z i = 0 ∨ ∃ b ∉ S, 2 • z i = z b := by sorry
