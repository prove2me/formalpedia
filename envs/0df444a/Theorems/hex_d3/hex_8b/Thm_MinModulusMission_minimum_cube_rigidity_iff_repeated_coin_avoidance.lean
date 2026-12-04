-- Prove2me | Theorems.hex_d3.hex_8b.Thm_MinModulusMission_minimum_cube_rigidity_iff_repeated_coin_avoidance
-- name    : MinModulusMission.minimum_cube_rigidity_iff_repeated_coin_avoidance
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T00:13:39.10311+00:00
-- url     : https://prove2.me/theorems/d38b17d1-8503-4e76-a773-2941d697725f
-- title:
--   An exact repeated-coin test for minimum-rigid subset-sum cubes
-- statement:
--   Let $z_1,\ldots,z_K$ be elements of an abelian group, and suppose their $2^K$ subset sums are distinct. The full sum $T=\sum_i z_i$ has its unique nonnegative integer representation of weight at most $K$ if and only if
--   $$T\ne 2z_i+\sum_j k_jz_j\qquad\text{whenever}\quad i\in\{1,\ldots,K\},\ k_j\ge0,\ \sum_jk_j+2\le K.$$
--   For $K\ge2$, this says that each $T-2z_i$ avoids the set of values representable using at most $K-2$ coins, with repetition allowed. The formulation using $\sum_jk_j+2\le K$ also covers $K=0,1$.
--
--   This equivalence provides an exact test of the minimum-weight hypothesis used in the cycle-quotient research. It holds in every abelian group and does not establish a modulus bound or a matching theorem.
-- source:
--   New equivalence. The finite bitset implementation is separately controlled against the existing multiplicity-counting dynamic program. No platform theorem dependencies or computational search results are used in the proof.

import Mathlib
open Finset

theorem MinModulusMission.minimum_cube_rigidity_iff_repeated_coin_avoidance (G : Type*) [AddCommGroup G] (K : ℕ) (z : Fin K → G)
    (hcube : Function.Injective (fun S : Finset (Fin K) => ∑ i ∈ S, z i)) :
    (∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1) ↔
    ∀ (i : Fin K) (k : Fin K → ℕ), (∑ j, k j) + 2 ≤ K →
      (∑ j, k j • z j) + 2 • z i ≠ ∑ j, z j := by sorry
