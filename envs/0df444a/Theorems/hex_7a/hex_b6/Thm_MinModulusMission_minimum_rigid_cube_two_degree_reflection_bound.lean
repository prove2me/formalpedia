-- Prove2me | Theorems.hex_7a.hex_b6.Thm_MinModulusMission_minimum_rigid_cube_two_degree_reflection_bound
-- name    : MinModulusMission.minimum_rigid_cube_two_degree_reflection_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-16T08:20:09.631971+00:00
-- url     : https://prove2.me/theorems/7ab64511-2808-4a6c-93fe-b41c5d4fbd5a
-- title:
--   Two-degree reflection bound outside a minimum-rigid cube
-- statement:
--   Let $G$ be a finite abelian group and let $z_1,\ldots,z_K\in G$. Assume the full sum has a unique representation of weight at most $K$: if $k_i\ge0$, $\sum_i k_i\le K$ and $\sum_i k_i z_i=\sum_i z_i$, then every $k_i=1$. Write
--   $$C=\left\{\sum_{i\in T}z_i:T\subseteq\{1,\ldots,K\}\right\},\qquad V_d=\left\{\sum_i k_i z_i:k_i\ge0,\ \sum_i k_i\le d\right\}.$$
--   For all nonnegative integers $r,s$ with $r+s\le K$,
--   $$|G|\ge 2^K+|V_r\setminus C|+|V_s\setminus C|.$$
--   The two degree limits may differ, so the bound applies at the two central degrees when $K$ is odd. It includes all multiplicity patterns, works in any finite abelian group, and requires no cyclicity or parity hypothesis. A numerical lower bound for the outside terms is a separate requirement; the statement alone does not prove the min-modulus mission.
-- source:
--   Generalizes the reflected-double count to all values with two arbitrary weight cutoffs whose sum is at most the dimension.

import Mathlib
open Finset
open scoped Classical

theorem MinModulusMission.minimum_rigid_cube_two_degree_reflection_bound (G : Type) [AddCommGroup G] [Fintype G]
    (K r s : ℕ) (hrs : r+s ≤ K) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i)=∑ i, z i → ∀ i, k i=1) :
    let C : Finset G := Finset.univ.image (fun S : Finset (Fin K) => ∑ i ∈ S, z i)
    let V : ℕ → Finset G := fun d => Finset.univ.filter (fun x =>
      ∃ k : Fin K → ℕ, (∑ i, k i) ≤ d ∧ (∑ i, k i • z i)=x)
    2^K+(V r \ C).card+(V s \ C).card ≤ Fintype.card G := by sorry
