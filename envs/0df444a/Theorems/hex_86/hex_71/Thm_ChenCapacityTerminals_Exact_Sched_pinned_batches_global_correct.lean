-- Prove2me | Theorems.hex_86.hex_71.Thm_ChenCapacityTerminals_Exact_Sched_pinned_batches_global_correct
-- name    : ChenCapacityTerminals.Exact.Sched.pinned_batches_global_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:17:22.201105+00:00
-- url     : https://prove2.me/theorems/8671eae0-ff43-586e-aa8f-c3e10780ee25
-- title:
--   Global minimum cut from the probe-and-pin schedule on $G$ and $G^{\mathrm{rev}}$ with an exact oracle
-- statement:
--   This is the global form of the probe-and-pin schedule, from the end of Section 4 of the source: "For a global cut, run the rooted algorithm on $G$ and $G^{\mathrm{rev}}$ with the same arbitrary root. Every directed cut either has its sink side excluding $r$ in the original graph or has its complementary sink side excluding $r$ in the reversal. Reversing the second result back and taking the cheaper candidate gives a global minimum cut." It is stated with a lawful exact oracle.
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$, and let $r\in V$ with $V\setminus\{r\}\ne\emptyset$. Let $J_0,\dots,J_K\subseteq V\setminus\{r\}$ be batches covering $V\setminus\{r\}$, and let $A_k=J_0\cup\dots\cup J_{k-1}$. For a network $H$ on $V$, the schedule on $H$ reports, for every $k\le K$ and every $t\in J_k\setminus A_k$, the shore returned by $O$ on the fixed-pair query $(H_k,r,t)$. Here $H_k$ is the contraction of $A_k\cup\{r\}$ into the root: its vertex set is $(V\setminus(A_k\cup\{r\}))\cup\{r\}$, it keeps the arcs of $H$ with head outside $A_k\cup\{r\}$, and it redirects their other tails to $r$.
--
--   Run the schedule on $G$ and on $G^{\mathrm{rev}}$, and take as candidates:
--   1. every shore reported on $G$;
--   2. the complement $V\setminus Y$ of every shore $Y$ reported on $G^{\mathrm{rev}}$.
--
--   Then a candidate of minimum $G$-cut value exists, and every such candidate is a global minimum cut of $G$: a proper nonempty $Z\subsetneq V$ with $f_G(Z)\le f_G(W)$ for every proper nonempty $W\subsetneq V$.
--
--   **Formalization Note.** $G^{\mathrm{rev}}$ is `reverseNetwork G`, lawfulness is `LawfulExactOracle`, and global optimality is `OptimalGlobal`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, after the proof of Theorem 1.1: 'run the rooted algorithm on G and G^rev with the same arbitrary root ... Reversing the second result back and taking the cheaper candidate gives a global minimum cut.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem pinned_batches_global_correct (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices.erase r).Nonempty)
    (J : ℕ → Finset ℕ) (K : ℕ) (hJ : ∀ k, J k ⊆ G.vertices.erase r)
    (hcover : ∀ v ∈ G.vertices.erase r, ∃ k ≤ K, v ∈ J k) :
    -- the reported shores of the pinned schedule, run on a network H with the same root and batches
    let A : ℕ → Finset ℕ := fun k => (range k).biUnion J
    let sched : Network → Finset (Finset ℕ) := fun H =>
      (range (K + 1)).biUnion fun k => (J k \ A k).image fun t =>
        (O ⟨⟨insert r (H.vertices \ (A k ∪ {r})),
          (H.arcs.filter (fun e => e.head ∈ H.vertices \ (A k ∪ {r}))).map
            (fun e => ⟨if e.tail ∈ H.vertices \ (A k ∪ {r}) then e.tail else r, e.head, e.capacity⟩)⟩,
          r, t⟩).shore
    -- run it on G and on G^rev, and reverse the second results back by complementation
    let cands : Finset (Finset ℕ) :=
      sched G ∪ (sched (reverseNetwork G)).image fun Y => G.vertices \ Y
    -- a cheapest candidate exists, and every cheapest candidate is a global minimum cut of G
    (∃ Z ∈ cands, ∀ Y ∈ cands, cut G Z ≤ cut G Y) ∧
    ∀ Z ∈ cands, (∀ Y ∈ cands, cut G Z ≤ cut G Y) → OptimalGlobal G Z := by sorry

end ChenCapacityTerminals.Exact.Sched
