-- Prove2me | Theorems.hex_90.hex_4d.Thm_MinModulusMission_minimum_rigid_seven_cube_four_target_bound
-- name    : MinModulusMission.minimum_rigid_seven_cube_four_target_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T09:27:20.135731+00:00
-- url     : https://prove2.me/theorems/904d3b3b-c6cf-4be3-89e3-1e239e00ac94
-- title:
--   A minimum-rigid seven-cube with fewer than four doubled targets has modulus at least 136
-- statement:
--   Let $q>0$ and let $z_1,\ldots,z_7\in\mathbb Z/q\mathbb Z$ be minimum rigid: if nonnegative integers $k_i$ satisfy $\sum k_i\le7$ and $\sum k_i z_i=\sum z_i$, then all $k_i=1$. Assume fewer than four indices $c$ are doubled targets, meaning $2z_a=z_c$ for some index $a$. Then
--   $$q\ge136.$$
--   This excludes the two remaining subcritical quotient moduli, 134 and 135, for an affine four-cycle in a valid eleven-tuple. No primitivity, unit-coordinate, or lifting assumption is required.
-- source:
--   Complete proof using the parity-fiber growth theorem and the injective-doubling count.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_seven_cube_four_target_bound (q : ℕ) (hq : 0 < q) (z : Fin 7 → ZMod q)
    (hmin : ∀ k : Fin 7 → ℕ, (∑ i, k i) ≤ 7 →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (ht : (Finset.univ.filter (fun c : Fin 7 => ∃ a, 2 • z a = z c)).card < 4) :
    136 ≤ q := by sorry
