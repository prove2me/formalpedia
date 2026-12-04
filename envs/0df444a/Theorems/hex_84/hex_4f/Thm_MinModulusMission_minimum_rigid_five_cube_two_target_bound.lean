-- Prove2me | Theorems.hex_84.hex_4f.Thm_MinModulusMission_minimum_rigid_five_cube_two_target_bound
-- name    : MinModulusMission.minimum_rigid_five_cube_two_target_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T10:51:22.861578+00:00
-- url     : https://prove2.me/theorems/844ffb90-d67a-4fad-a9b6-f50cbf15dc2e
-- title:
--   A certified lower bound for a minimum-rigid five-cube with fewer than two doubled targets
-- statement:
--   Let $q>0$ and let $z_1,\ldots,z_5\in\mathbb Z/q\mathbb Z$ be minimum rigid: the only nonnegative multiplicity vector of total weight at most five representing $\sum_i z_i$ is the all-ones vector. Assume fewer than two indices $c$ are doubled targets, meaning $2z_a=z_c$ for some index $a$. Then
--   $$q\ge42.$$
--   This strengthens the parity reduction $q\ge40$ by excluding moduli 40 and 41 with kernel-checked finite certificates, including proofs of normalization and of every pruning condition. It supplies the quotient estimate needed for an affine two-cycle in a valid seven-tuple; it is not the universal min-modulus conjecture.
-- source:
--   Complete proof with its finite checker, normalization, and kernel certificate modules.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_five_cube_two_target_bound (q : ℕ) (hq : 0 < q) (z : Fin 5 → ZMod q)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i = 1)
    (ht : (Finset.univ.filter (fun c : Fin 5 => ∃ a, 2 • z a = z c)).card < 2) :
    42 ≤ q := by sorry
