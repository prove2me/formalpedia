-- Prove2me | Theorems.hex_d0.hex_85.Thm_ChenCapacityTerminals_Exact_Sched_pinned_batches_oracle_correct
-- name    : ChenCapacityTerminals.Exact.Sched.pinned_batches_oracle_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:01:45.503593+00:00
-- url     : https://prove2.me/theorems/d085f98e-2818-54fb-8394-b0733cce65ca
-- title:
--   Probe-and-pin schedule with an exact oracle: the cheapest reported shore is a rooted minimum cut
-- statement:
--   This is the correctness of the probe-and-pin schedule of Section 4 of the source at a good scale, stated with a lawful exact oracle. Each batch of terminals is queried after all earlier batches have been pinned, that is, contracted into the root. As the proof of Theorem 1.1 puts it: "All reported candidates, even at an incorrect guess, are original cuts. Selecting the cheapest over all scales proves rooted correctness." The overview (Section 1) describes the same pattern: "Once a full-graph probe has been made to each selected terminal, either it has already recovered a minimum cut or an optimal sink side is disjoint from all tested vertices. In the second case we can contract those vertices to the root."
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$, and let $r\in V$ with $V\setminus\{r\}\ne\emptyset$. Let $J_0,\dots,J_K\subseteq V\setminus\{r\}$ be batches of terminals that together cover $V\setminus\{r\}$. For each $k$:
--   1. let $A_k=J_0\cup\dots\cup J_{k-1}$ be the pinned vertices and $C_k=V\setminus(A_k\cup\{r\})$;
--   2. let $R_k$ be the contraction of $A_k\cup\{r\}$ to the root: vertex set $C_k\cup\{r\}$, the arcs of $G$ with head in $C_k$, and tails outside $C_k$ redirected to $r$;
--   3. for each $t\in J_k\setminus A_k$, issue one fixed-pair query $(R_k,r,t)$ to $O$, and report its shore.
--
--   Then a reported shore of minimum $G$-cut value exists, and every reported shore $Z$ of minimum value is a rooted minimum sink side of $G$:
--   $$
--   f_G(Z)=\lambda=\min_{\emptyset\ne Y\subseteq V\setminus\{r\}}f_G(Y).
--   $$
--
--   **Formalization Note.** The pinned sets are `(range k).biUnion J`, the reported shores are a `Finset (Finset ℕ)`, lawfulness is `LawfulExactOracle`, and optimality is `OptimalRoot`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 schedule and proof of Theorem 1.1 ('Selecting the cheapest over all scales proves rooted correctness'); Section 1, 'When can terminal queries share work?' ('we can contract those vertices to the root').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem pinned_batches_oracle_correct (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices.erase r).Nonempty)
    -- batches J 0, ..., J K of nonroot terminals covering every nonroot vertex
    (J : ℕ → Finset ℕ) (K : ℕ) (hJ : ∀ k, J k ⊆ G.vertices.erase r)
    (hcover : ∀ v ∈ G.vertices.erase r, ∃ k ≤ K, v ∈ J k) :
    -- before batch k, the earlier batches are pinned: contracted together with r to the root
    let A : ℕ → Finset ℕ := fun k => (range k).biUnion J
    let C : ℕ → Finset ℕ := fun k => G.vertices \ (A k ∪ {r})
    let R : ℕ → Network := fun k => ⟨insert r (C k), (G.arcs.filter (fun e => e.head ∈ C k)).map
        (fun e => ⟨if e.tail ∈ C k then e.tail else r, e.head, e.capacity⟩)⟩
    -- every unpinned terminal t of batch k gets one fixed-pair oracle query (R k, r, t)
    let cands : Finset (Finset ℕ) :=
      (range (K + 1)).biUnion fun k => (J k \ A k).image fun t => (O ⟨R k, r, t⟩).shore
    -- a cheapest reported shore exists, and every cheapest one is a rooted optimum of G
    (∃ Z ∈ cands, ∀ Y ∈ cands, cut G Z ≤ cut G Y) ∧
    ∀ Z ∈ cands, (∀ Y ∈ cands, cut G Z ≤ cut G Y) → OptimalRoot G r Z := by sorry

end ChenCapacityTerminals.Exact.Sched
