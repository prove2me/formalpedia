-- Prove2me | Theorems.hex_a9.hex_ae.Thm_ChenCapacityTerminals_Exact_Sched_good_scale_rooted_correct
-- name    : ChenCapacityTerminals.Exact.Sched.good_scale_rooted_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:14:16.061876+00:00
-- url     : https://prove2.me/theorems/a9ae6ffd-d70b-5ed5-bcea-3b77090146e2
-- title:
--   Theorem 1.1 rooted correctness: the first batch testing an optimal side recovers $\lambda$ by one flow
-- statement:
--   This is the rooted-correctness argument of the proof of Theorem 1.1 at a good scale: "Fix a good guess $L\le\lambda<2L$ and an optimal rooted sink side $S$. ... Consider the first batch that tests a vertex $t\in S$. Such a batch exists since the last one tests every remaining vertex. In the initial batch a full-graph $r$-to-$t$ cut has value $\lambda$. In a later batch, every previously pinned vertex lies outside $S$. Its image remains feasible for $t$ with cost $\lambda$, and every admissible side in the contraction is an original rooted side. Hence the exact $q$-to-$t$ value is $\lambda$."
--
--   Let $G$ be a valid loopless directed network on $V$ with root $r$, and let $S$ be an optimal rooted sink side of value $\lambda$. Let $J_0,\dots,J_K$ be the batches, such that every vertex of $S$ is tested in some batch. Before batch $k$, the vertices of $J_0\cup\dots\cup J_{k-1}$ are pinned, i.e. identified with the root. Then there are a batch $k\le K$ and a tested vertex $t\in J_k\cap S$ such that:
--   1. all vertices pinned before batch $k$ lie outside $S$;
--   2. a single flow from the contracted root to $t$ in the contraction of batch $k$ has value exactly $\lambda$;
--   3. its minimum-cut shore $X$ contains $t$, survives the contraction, and is a global rooted minimum cut of $G$.
--
--   For $k=0$ nothing is pinned and the contraction is the full graph (with arcs into $r$ dropped).
--
--   **Formalization Note.** The contraction of batch $k$ is the mission `Network` on `insert r (C k)` with $C_k=V\setminus(J_0\cup\dots\cup J_{k-1}\cup\{r\})$. Optimality is the mission predicate `OptimalRoot`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, proof of Theorem 1.1 (rooted correctness at a good guess: first batch that tests a vertex of S, pinned vertices outside S, exact q-to-t value lambda).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem good_scale_rooted_correct (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head) (r : ℕ)
    -- S is an optimal rooted sink side, of value λ = cut G S
    (S : Finset ℕ) (hS : RootSide G r S) (hSopt : ∀ Y, RootSide G r Y → cut G S ≤ cut G Y)
    -- the batches J 0, ..., J K; the last one tests every remaining vertex
    (J : ℕ → Finset ℕ) (K : ℕ) (hcover : ∀ v ∈ S, ∃ k ≤ K, v ∈ J k) :
    -- before batch k the vertices of the earlier batches are pinned; the region and contraction
    let C : ℕ → Finset ℕ := fun k => G.vertices \ ((range k).biUnion J ∪ {r})
    let R : ℕ → Network := fun k => ⟨insert r (C k), (G.arcs.filter (fun e => e.head ∈ C k)).map
        (fun e => ⟨if e.tail ∈ C k then e.tail else r, e.head, e.capacity⟩)⟩
    -- some batch k tests a vertex t ∈ S while all its pins lie outside S, and a single flow
    -- from the contracted root to t returns a global rooted minimum cut
    ∃ k ≤ K, ∃ t ∈ J k, t ∈ S ∧ Disjoint ((range k).biUnion J) S ∧
      ∃ (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
        (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight (R k) {u} {v}) ∧
        (∀ v ∈ (R k).vertices, v ≠ r → v ≠ t →
          ((R k).vertices.sum fun u => g u v) - ((R k).vertices.sum fun w => g v w) = 0) ∧
        ((R k).vertices.sum fun u => g u t) - ((R k).vertices.sum fun w => g t w) = cut G S ∧
        X ⊆ C k ∧ t ∈ X ∧ OptimalRoot G r X := by sorry

end ChenCapacityTerminals.Exact.Sched
