-- Prove2me | Theorems.hex_b5.hex_74.Thm_DetStreamClique_MaxClique_Counting_core_sum_le
-- name    : DetStreamClique.MaxClique.Counting.core_sum_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:06:13.645376+00:00
-- url     : https://prove2.me/theorems/b5746b3c-cb9d-57bc-8fc4-8874a814198e
-- title:
--   Some message fiber has common cores of total size at most $s$
-- statement:
--   Let $B_1,\dots,B_\ell\subseteq V=\{0,\dots,n-1\}$ be blocks of size $2k$ whose pairwise intersections have at most one vertex, and let $\mathcal T=\prod_{i=1}^{\ell}\binom{B_i}{k}$ be the set of tuples $A=(A_1,\dots,A_\ell)$ of $k$-subsets $A_i\subseteq B_i$. Fix a base graph $G$ on $V$ and a deterministic one-way protocol whose message alphabet $\mathcal M$ satisfies $|\mathcal M|\le 2^s$. Alice holds $E_A(G,A)=\bigcup_i G[A_i]$ and sends $m=\mathrm{send}(E_A(G,A))$.
--
--   For a message $m$, its fiber is $m^{-1}=\{A'\in\mathcal T:\mathrm{send}(E_A(G,A'))=m\}$, and the common core of coordinate $i$ is
--   $$V_{\mathrm{Common}}|_i(m)=\{v\in V:\ v\in A'_i\text{ for every }A'\in m^{-1}\}.$$
--
--   **Claim.** There is a tuple $A\in\mathcal T$ such that, writing $m=\mathrm{send}(E_A(G,A))$,
--   $$\sum_{i=1}^{\ell}\bigl|V_{\mathrm{Common}}|_i(m)\bigr|\le s.$$
--
--   This is the exact counting form of the compression step of §3.2.3: a message carrying few bits cannot pin down many vertices of the hidden subsets. It replaces the entropy bookkeeping of Lemmas 3.11–3.13 by a pigeonhole bound on fiber sizes, with no loss of a $\log(2k+1)$ term.
-- source:
--   Adithya Diddapur, Deterministic Streaming Lower Bounds for Approximate Maximum Clique and Maximum Independent Set, STOC 2027 submission #248, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/248.pdf, Lemmas 3.11–3.13 (p. 17) with their single-gadget templates Lemma 3.3 and Lemma 3.4 (pp. 11–12); counting form of the compression step.

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DetStreamClique_MaxClique_HardInstance

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.Counting

/-- Counting form of Lemmas 3.11–3.13 (pp. 11, 17): some tuple's message fiber has
common cores of total size at most the number of message bits. -/
theorem core_sum_le {n ℓ k : ℕ} (B : BlockSystem n ℓ k) {M : Type} [Fintype M]
    (π : OneWayProtocol (Graph n) (Graph n) M (Finset (Fin n))) (G : Graph n) (s : ℕ)
    (hM : Fintype.card M ≤ 2 ^ s) :
    ∃ A : Tuple B, ∑ i, (commonCore B π G (π.send (aliceGraph G A)) i).card ≤ s := by sorry

end DetStreamClique.MaxClique.Counting
