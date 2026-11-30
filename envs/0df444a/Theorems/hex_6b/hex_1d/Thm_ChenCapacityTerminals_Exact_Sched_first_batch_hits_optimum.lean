-- Prove2me | Theorems.hex_6b.hex_1d.Thm_ChenCapacityTerminals_Exact_Sched_first_batch_hits_optimum
-- name    : ChenCapacityTerminals.Exact.Sched.first_batch_hits_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:12:36.609336+00:00
-- url     : https://prove2.me/theorems/6b1d9e2d-f997-4ccc-a7cc-061d62828324
-- title:
--   Theorem 1.1 correctness: the first batch testing a vertex of $S$ has pinned value $\lambda$
-- statement:
--   This is the correctness step in the proof of Theorem 1.1: the first batch that tests a vertex of an optimal side recovers the optimum value.
--
--   Let $f$ be the rooted cut function and $S$ a nonempty optimal rooted sink side: $r\notin S$, and $f(S)\le f(X)$ for every nonempty $X$ avoiding $r$. Let the batches $J_0,\dots,J_K$ together test every vertex of $S$, as the last batch tests all remaining vertices. Then there are a batch $k\le K$ and a terminal $t\in S\cap J_k$ such that:
--
--   1. every previously pinned vertex lies outside $S$: $J_j\cap S=\emptyset$ for all $j<k$;
--   2. $S$ is admissible for $t$ after the earlier batches are contracted into the root, since it contains $t$, avoids $r$, and avoids every $J_j$ with $j<k$;
--   3. no admissible side for $t$ is cheaper: every $X\ni t$ that avoids $r$ and all $J_j$ with $j<k$ has $f(X)\ge f(S)$.
--
--   Hence the exact pinned $q$-to-$t$ value in batch $k$ is $\lambda=f(S)$, and Theorem 3.2 recovers a minimum cut of that value.
--
--   In the paper: "Consider the first batch that tests a vertex $t\in S$. Such a batch exists since the last one tests every remaining vertex. … In a later batch, every previously pinned vertex lies outside $S$. Its image remains feasible for $t$ with cost $\lambda$, and every admissible side in the contraction is an original rooted side. Hence the exact $q$-to-$t$ value is $\lambda<U$."
--
--   **Formalization Note.** A pinned set is modelled by disjointness from the earlier batches. Contracted sides are identified with original sides, which preserves their entering capacity (Section 3).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, proof of Theorem 1.1, first paragraph: 'Consider the first batch that tests a vertex t ∈ S ... every previously pinned vertex lies outside S. Its image remains feasible for t with cost λ ... Hence the exact q-to-t value is λ < U.'

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

theorem first_batch_hits_optimum {V : Type} [DecidableEq V] (r : V) (f : Finset V → ℝ) (S : Finset V)
    (hS : S.Nonempty) (hrS : r ∉ S)
    -- S is an optimal rooted sink side
    (hopt : ∀ X : Finset V, r ∉ X → X.Nonempty → f S ≤ f X)
    -- the batches J 0, ..., J K test every vertex of S (the last batch tests all remaining vertices)
    (J : ℕ → Finset V) (K : ℕ) (hcover : ∀ v ∈ S, ∃ k ≤ K, v ∈ J k) :
    ∃ k ≤ K, ∃ t ∈ S, t ∈ J k ∧
      -- every previously pinned vertex lies outside S
      (∀ j < k, Disjoint (J j) S) ∧
      -- S is admissible for t after contracting the earlier batches to the root
      (t ∈ S ∧ r ∉ S ∧ ∀ j < k, Disjoint (J j) S) ∧
      -- and no admissible side for t is cheaper: the pinned q-to-t value is λ = f S
      (∀ X : Finset V, t ∈ X → r ∉ X → (∀ j < k, Disjoint (J j) X) → f S ≤ f X) := by sorry

end ChenCapacityTerminals.Exact.Sched
