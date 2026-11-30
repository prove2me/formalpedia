-- Prove2me | Theorems.hex_55.hex_b6.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_example
-- name    : ChenCapacityTerminals.Exact.Batch.overlapping_regions_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:27:39.124037+00:00
-- url     : https://prove2.me/theorems/55b63c3a-3bc9-41d6-b9c6-5dd6343b2462
-- title:
--   Theorem 3.2 example: sibling minimizing regions $\{x,1,2\}$ and $\{x,3,4\}$ overlap at $x$
-- statement:
--   This is the "Overlapping regions" example after Theorem 3.2 (Figure 1): "take a root $q$, four terminals $1,2,3,4$, and a nontarget $x$. Add $q\to x$ of capacity one, $q\to i$ of capacity one for each terminal, and $x\to i$ of capacity ten for each terminal. Use $U=5$."
--
--   Encode the vertices as $\{0,\dots,5\}$: $0=q$, the terminals are $1,2,3,4$, and $5=x$. Write $f(X)$ for the capacity entering $X$. Then:
--   1. For $J_1=\{1,2\}$, the set $\{x,1,2\}$ is the unique minimizer of
--   $$f(X)-5\,|J_1\cap X|$$
--   over all nonroot sets $X$, including the empty set.
--   2. For $J_2=\{3,4\}$, the unique minimizer is $\{x,3,4\}$.
--   3. The two regions share $x$, and their surviving terminal counts add to four.
--   4. Every terminal $i$ has minimum $q$-to-$i$ cut value $2$, witnessed by $\{i,x\}$.
--
--   The example shows that sibling regions in the batching recursion of Theorem 3.2 can genuinely overlap in nontarget vertices. The size accounting charges each region only to its own disjoint terminal labels.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, paragraph 'Overlapping regions' after the proof of Theorem 3.2, and Figure 1.

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Batch

theorem overlapping_regions_example :
    let cap : Fin 6 → Fin 6 → ℤ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let f : Finset (Fin 6) → ℤ := fun X => X.sum fun v => (Finset.univ \ X).sum fun u => cap u v
    -- (i) {x,1,2} is the unique minimizer of f(X) - 5 |J₁ ∩ X| over nonroot X, J₁ = {1,2}
    (∀ X : Finset (Fin 6), (0 : Fin 6) ∉ X →
      f {5, 1, 2} - 5 * (({1, 2} : Finset (Fin 6)) ∩ {5, 1, 2}).card ≤
        f X - 5 * (({1, 2} : Finset (Fin 6)) ∩ X).card ∧
      (f X - 5 * (({1, 2} : Finset (Fin 6)) ∩ X).card =
        f {5, 1, 2} - 5 * (({1, 2} : Finset (Fin 6)) ∩ {5, 1, 2}).card → X = {5, 1, 2})) ∧
    -- (ii) {x,3,4} is the unique minimizer for J₂ = {3,4}
    (∀ X : Finset (Fin 6), (0 : Fin 6) ∉ X →
      f {5, 3, 4} - 5 * (({3, 4} : Finset (Fin 6)) ∩ {5, 3, 4}).card ≤
        f X - 5 * (({3, 4} : Finset (Fin 6)) ∩ X).card ∧
      (f X - 5 * (({3, 4} : Finset (Fin 6)) ∩ X).card =
        f {5, 3, 4} - 5 * (({3, 4} : Finset (Fin 6)) ∩ {5, 3, 4}).card → X = {5, 3, 4})) ∧
    -- (iii) the two regions share x and their surviving terminal counts add to four
    (5 : Fin 6) ∈ ({5, 1, 2} : Finset (Fin 6)) ∩ {5, 3, 4} ∧
    (({1, 2} : Finset (Fin 6)) ∩ {5, 1, 2}).card + (({3, 4} : Finset (Fin 6)) ∩ {5, 3, 4}).card = 4 ∧
    -- (iv) every terminal i has minimum q-to-i cut value two, witnessed by {i, x}
    (∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 4 →
      (∀ X : Finset (Fin 6), (0 : Fin 6) ∉ X → i ∈ X → 2 ≤ f X) ∧ f {i, 5} = 2) := by sorry

end ChenCapacityTerminals.Exact.Batch
