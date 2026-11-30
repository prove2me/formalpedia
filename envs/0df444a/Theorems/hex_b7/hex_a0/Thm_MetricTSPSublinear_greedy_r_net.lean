-- Prove2me | Theorems.hex_b7.hex_a0.Thm_MetricTSPSublinear_greedy_r_net
-- name    : MetricTSPSublinear.greedy_r_net
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:02:49.275367+00:00
-- url     : https://prove2.me/theorems/b7a0dcc5-8ed5-55f9-83bd-2be39432c28b
-- title:
--   Greedy $r$-net: covering, packing, and $|N|\cdot n$ queries
-- statement:
--   The greedy $r$-net construction from the overview of Azarmehr–Behnezhad (Section 2.2.1): "An $r$-net refers to a vertex set $N$, such that (1) for any vertex $v\in V$, it holds that $d(v,N)\le r$ and (2) for any two vertices $u,v\in N$, it holds that $d(u,v)>r$. ... one can compute an $r$-net greedily using $O(|N|\cdot n)$ queries, by repeatedly adding a vertex $v$ with $d(v,N)>r$ to $N$ and querying all its distances."
--
--   **Setting.** $d$ is a symmetric distance function on a set $X$ with $d(v,v)=0$, and $r\ge0$. The vertices are listed as $L=(v_1,\dots,v_n)$. The greedy procedure scans $L$ in order with a current set $N$, initially empty, and a query counter $c$, initially $0$. At vertex $v$ it compares $v$ with every $u\in N$, which costs $|N|$ queries. If $d(v,u)>r$ for all $u\in N$, it adds $v$ to $N$.
--
--   **Claim.** The final set $N$ and counter $c$ satisfy:
--
--   1. $N\subseteq\{v_1,\dots,v_n\}$;
--   2. (covering) every $v_i$ has some $u\in N$ with $d(v_i,u)\le r$;
--   3. (packing) any two distinct $u,w\in N$ satisfy $d(u,w)>r$;
--   4. (query count) $c\le n\cdot|N|$.
--
--   Items 1–3 say that $N$ is an $r$-net of the listed vertices, and item 4 is the $O(|N|\cdot n)$ query bound.
--
--   **Formalization Note** The procedure is written as a `List.foldl` over pairs $(N,c)$. The counter adds $|N|$ at every scanned vertex, matching the comparisons made.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.2.1, r-net definition and greedy construction (p.5)

import Mathlib

namespace MetricTSPSublinear

theorem greedy_r_net {X : Type} [DecidableEq X] (d : X → X → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (hzero : ∀ v, d v v = 0) (r : ℝ) (hr : 0 ≤ r) (L : List X) :
    let res := L.foldl (fun (p : Finset X × ℕ) v =>
      (if ∀ u ∈ p.1, r < d v u then insert v p.1 else p.1, p.2 + p.1.card)) (∅, 0)
    res.1 ⊆ L.toFinset ∧
    (∀ v ∈ L, ∃ u ∈ res.1, d v u ≤ r) ∧
    (∀ u ∈ res.1, ∀ w ∈ res.1, u ≠ w → r < d u w) ∧
    res.2 ≤ L.length * res.1.card := by sorry

end MetricTSPSublinear
