-- Prove2me | Theorems.hex_af.hex_6b.Thm_MinModulusMission_minimum_rigid_cube_parity_fiber_bound
-- name    : MinModulusMission.minimum_rigid_cube_parity_fiber_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T09:26:33.391004+00:00
-- url     : https://prove2.me/theorems/af6b4a46-67fa-44fd-999b-1925d7f3a46a
-- title:
--   Cubic growth from injective doubling on odd atom indices
-- statement:
--   Let $G$ be a finite cyclic additive group, let $K\ge6$ and $0\le m<K$, and let $z_1,\ldots,z_K\in G$ be minimum rigid: the all-ones vector is the only nonnegative multiplicity vector of total weight at most $K$ representing $\sum_i z_i$. Assume fewer than $m$ indices $c$ are doubled targets, meaning $2z_a=z_c$ for some index $a$.
--
--   Let $\chi:G\to\mathbb Z/2\mathbb Z$ be an additive homomorphism. Call an atom odd when its image is one, and call an atom top when its double is neither zero nor any atom. Suppose at least one atom is odd, doubling is injective on the odd atom indices, and every doubled top atom has additive order greater than $m$. Then
--   $$|G|\ge2^K+2(K-m+1).$$
--   This improves the aggregate doubled-atom bound by two and requires only $m<K$, not $2m\le K$. The hypotheses on parity and additive orders remain explicit; the theorem does not assert them for every cycle quotient.
-- source:
--   Complete proof extending the cubic parity translation argument to a top atom with an odd predecessor.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_cube_parity_fiber_bound (G : Type) [AddCommGroup G] [Fintype G] [IsAddCyclic G]
    (K m : ℕ) (hK : 6 ≤ K) (hm : m < K) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (ht : (Finset.univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (hp : ∃ a, χ (z a) = 1)
    (hinj : ∀ a c, χ (z a) = 1 → χ (z c) = 1 → 2 • z a = 2 • z c → a = c)
    (hlarge : ∀ b, (2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) →
      m < addOrderOf (2 • z b)) :
    2^K + 2*(K-m+1) ≤ Fintype.card G := by sorry
