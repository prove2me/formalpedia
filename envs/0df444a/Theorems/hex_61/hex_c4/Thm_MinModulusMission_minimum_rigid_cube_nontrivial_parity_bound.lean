-- Prove2me | Theorems.hex_61.hex_c4.Thm_MinModulusMission_minimum_rigid_cube_nontrivial_parity_bound
-- name    : MinModulusMission.minimum_rigid_cube_nontrivial_parity_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T09:48:33.888146+00:00
-- url     : https://prove2.me/theorems/61c43a72-b8fe-45f3-b90e-8b776f5d4a8f
-- title:
--   Nontrivial parity and large top-double orders force cubic growth
-- statement:
--   Let $G$ be a finite cyclic additive group, let $K\ge6$ and $0\le m<K$, and let $z_1,\ldots,z_K\in G$ be minimum rigid: the only nonnegative multiplicity vector of total weight at most $K$ representing $\sum_i z_i$ is the all-ones vector. Assume fewer than $m$ indices $c$ are doubled targets, meaning $2z_a=z_c$ for some index $a$.
--
--   Let $\chi:G\to\mathbb Z/2\mathbb Z$ be an additive homomorphism, and suppose at least one atom has image one. Call $z_b$ top when $2z_b$ is neither zero nor any atom. Assume every doubled top atom has additive order greater than $m$. Then
--   $$|G|\ge2^K+2(K-m+1).$$
--   No injectivity assumption on doubling is required, even within a parity class. The dimension assumption is only $K\ge6$ and $m<K$. The bound improves the reflected doubled-atom count by two; nontrivial parity and the large-order condition remain explicit hypotheses.
-- source:
--   Strengthens the parity-fiber argument by removing every odd predecessor of the selected top atom and proving that the remaining set is nonempty.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_cube_nontrivial_parity_bound (G : Type) [AddCommGroup G] [Fintype G] [IsAddCyclic G]
    (K m : ℕ) (hK : 6 ≤ K) (hm : m < K) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (ht : (Finset.univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (hp : ∃ a, χ (z a) = 1)
    (hlarge : ∀ b, (2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) →
      m < addOrderOf (2 • z b)) :
    2^K + 2*(K-m+1) ≤ Fintype.card G := by sorry
