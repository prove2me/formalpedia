-- Prove2me | Theorems.hex_6b.hex_29.Thm_MinModulusMission_minimum_rigid_cube_cubic_parity_bound
-- name    : MinModulusMission.minimum_rigid_cube_cubic_parity_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T08:57:57.899793+00:00
-- url     : https://prove2.me/theorems/6b29b05e-2498-4ecd-bdc7-efcd5c316125
-- title:
--   Cubic parity improvement for a minimum-rigid cyclic cube
-- statement:
--   Let $G$ be a finite cyclic additive group, let $K\ge6$, and let $0\le m<K$. Suppose $z_1,\ldots,z_K\in G$ is minimum rigid: the only nonnegative multiplicities of total weight at most $K$ representing $\sum_i z_i$ are all ones. Assume fewer than $m$ distinct atoms are doubled targets, meaning that fewer than $m$ indices $c$ satisfy $2z_a=z_c$ for some $a$.
--
--   Let $\chi:G\to\mathbb Z/2\mathbb Z$ be an additive homomorphism. Call an atom odd if its image under $\chi$ is one, and call $z_b$ top if $2z_b$ is neither zero nor any atom. Suppose at least one of the following holds:
--
--   1. An odd atom has double zero.
--   2. There is exactly one odd atom.
--   3. There is an odd top atom $z_b$ whose double has additive order greater than $m$.
--
--   Then
--   $$|G|\ge 2^K+2(K-m+1).$$
--
--   Each condition forces an odd value representable with at most three coins outside the subset-sum cube. It is distinct from all doubled top values, which are even. Minimum rigidity makes this outside family disjoint from its reflection through the full sum, giving the two extra points in the bound. The parity criteria are explicit hypotheses; this statement does not assert that every remaining short-cycle quotient satisfies them and does not complete the min-modulus mission.
-- source:
--   Complete standalone proof using the previously proved minimum-rigidity, cyclic doubled-fibre, and reflected outside-count arguments. Three explicit parity criteria force an extra cubic outside value.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_cube_cubic_parity_bound (G : Type) [AddCommGroup G] [Fintype G] [IsAddCyclic G]
    (K m : ℕ) (hK : 6 ≤ K) (hm : m < K) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (ht : (Finset.univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2)
    (hparity :
      (∃ a, χ (z a) = 1 ∧ 2 • z a = 0) ∨
      (∃ a, χ (z a) = 1 ∧ ∀ c, χ (z c) = 1 → c = a) ∨
      (∃ b, χ (z b) = 1 ∧ (2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) ∧
        m < addOrderOf (2 • z b))) :
    2^K + 2*(K-m+1) ≤ Fintype.card G := by sorry
