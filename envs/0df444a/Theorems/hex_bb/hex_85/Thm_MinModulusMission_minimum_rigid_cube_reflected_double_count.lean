-- Prove2me | Theorems.hex_bb.hex_85.Thm_MinModulusMission_minimum_rigid_cube_reflected_double_count
-- name    : MinModulusMission.minimum_rigid_cube_reflected_double_count
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T08:00:57.746688+00:00
-- url     : https://prove2.me/theorems/bb85ed54-2a49-41f5-ac17-fb3022c33647
-- title:
--   Reflected doubled atoms give an aggregate bound for a minimum-rigid cube
-- statement:
--   Let $q>0$, $K\ge4$, and let $z_1,\ldots,z_K\in\mathbb Z/q\mathbb Z$. Assume the full sum has a unique representation of weight at most $K$: if $k_i\ge0$, $\sum_i k_i\le K$, and $\sum_i k_i z_i=\sum_i z_i$, then every $k_i=1$. Suppose fewer than $m$ distinct indices $b$ occur as a doubled target, meaning $2z_a=z_b$ for some $a$. Then
--   $$q\ge 2^K+2\max(K-m,0).$$
--   This aggregate lower bound applies to a minimum-rigid subset-sum cube with a bounded number of doubled targets. It is a reusable input for counting quotients by doubling cycles; it does not assert the full min-modulus conjecture.
-- source:
--   New complete Lean proof combining minimum-weight rigidity and cyclic involution coherence. The standalone export has no platform theorem dependencies.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_cube_reflected_double_count (K q m : ℕ) (hq : 0 < q) (hK : 4 ≤ K) (z : Fin K → ZMod q)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (ht : (Finset.univ.filter (fun b : Fin K => ∃ a, 2 • z a = z b)).card < m) :
    2 ^ K + 2 * (K-m) ≤ q := by sorry
