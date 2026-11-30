-- Prove2me | Theorems.hex_79.hex_db.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_network
-- name    : ChenCapacityTerminals.Exact.Batch.overlapping_regions_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:43:27.215414+00:00
-- url     : https://prove2.me/theorems/79dbbfa9-b220-4dde-a77e-37e85ecd5b9f
-- title:
--   Figure 1 overlapping regions as a network: unique minimizing regions $\{x,1,2\}$, $\{x,3,4\}$ and pair value two
-- statement:
--   This is the "Overlapping regions" example of Section 3 of the source (Figure 1), stated on the mission's network type with Lemma 3.1's region objective $f(X)-U|J\cap X|$. The source reads: "take a root $q$, four terminals $1,2,3,4$, and a nontarget $x$. Add $q\to x$ of capacity one, $q\to i$ of capacity one for each terminal, and $x\to i$ of capacity ten for each terminal. Use $U=5$. For $J_1=\{1,2\}$ the unique minimizing region is $\{x,1,2\}$, and for $J_2=\{3,4\}$ it is $\{x,3,4\}$ ... Each individual terminal has a cut of value two, witnessed by the set consisting of that terminal and $x$."
--
--   Label $q=0$, the terminals $1,2,3,4$ and $x=5$. Let $G$ be the network with one arc record $u\to v$ for every ordered pair of vertices, carrying the example's capacity (zero where there is no arc), and let $f$ be its cut function. Then:
--   1. $G$ is valid;
--   2. for $J_1=\{1,2\}$, the region $\{x,1,2\}$ is the unique minimizer of
--   $$
--   X\mapsto f(X)-5\,|J_1\cap X|
--   $$
--   over rooted sink sides $X$ (nonempty, avoiding $q$);
--   3. for $J_2=\{3,4\}$, the region $\{x,3,4\}$ is likewise the unique minimizer;
--   4. for every terminal $i$, the set $\{i,x\}$ is a minimum $q$-to-$i$ sink side, of value $2$.
--
--   The two regions share the nontarget $x$. So regions from different groups genuinely overlap, which the accounting of Theorem 3.2 permits.
--
--   **Formalization Note.** Arc records of zero capacity do not change any cut value.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, paragraph 'Overlapping regions' and Figure 1 (pp. 7-8): 'For J1 = {1,2} the unique minimizing region is {x,1,2}, and for J2 = {3,4} it is {x,3,4} ... Each individual terminal has a cut of value two'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem overlapping_regions_network :
    -- root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    -- one arc record for every ordered pair of vertices
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    G.Valid ∧
    -- with U = 5, {x,1,2} is the unique minimizer of f(X) - U |J₁ ∩ X| over rooted sides, J₁ = {1,2}
    (∀ X, RootSide G 0 X →
      cut G {5, 1, 2} - 5 * ((({1, 2} : Finset ℕ) ∩ {5, 1, 2}).card : ℝ) ≤
        cut G X - 5 * ((({1, 2} : Finset ℕ) ∩ X).card : ℝ) ∧
      (cut G X - 5 * ((({1, 2} : Finset ℕ) ∩ X).card : ℝ) =
        cut G {5, 1, 2} - 5 * ((({1, 2} : Finset ℕ) ∩ {5, 1, 2}).card : ℝ) → X = {5, 1, 2})) ∧
    -- ... and {x,3,4} is the unique minimizer for J₂ = {3,4}
    (∀ X, RootSide G 0 X →
      cut G {5, 3, 4} - 5 * ((({3, 4} : Finset ℕ) ∩ {5, 3, 4}).card : ℝ) ≤
        cut G X - 5 * ((({3, 4} : Finset ℕ) ∩ X).card : ℝ) ∧
      (cut G X - 5 * ((({3, 4} : Finset ℕ) ∩ X).card : ℝ) =
        cut G {5, 3, 4} - 5 * ((({3, 4} : Finset ℕ) ∩ {5, 3, 4}).card : ℝ) → X = {5, 3, 4})) ∧
    -- every terminal i has a minimum q-to-i sink side {i, x} of value two
    (∀ i ∈ ({1, 2, 3, 4} : Finset ℕ), OptimalPair G 0 i {i, 5} ∧ cut G {i, 5} = 2) := by sorry

end ChenCapacityTerminals.Exact.Batch
