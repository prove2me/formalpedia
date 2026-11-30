-- Prove2me | Theorems.hex_be.hex_37.Thm_PaceSSSP517_Certified_local_exact
-- name    : PaceSSSP517.Certified.local_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:25.378523+00:00
-- url     : https://prove2.me/theorems/be37e21a-b06b-47d5-bbc4-d5b556674e5a
-- title:
--   Exact local shortest paths and shortest-path tree
-- statement:
--   Exactness of the local shortest-path computation used in every Pass A of PACE.
--
--   Let $G=(V,E,w)$ be a weighted graph on $V=\{0,\dots,n-1\}$ with positive edge weights, let $K\subseteq E$ be a connected set of edges and let $s_0\in V$. Write $\mathrm{dist}_K(u,v)$ for the infimum of walk costs from $u$ to $v$ using edges of $K$, and $d_K$ for the profile computed by $n-1$ synchronous Bellman–Ford relaxations from $s_0$ inside $K$. Then:
--
--   1. every $\mathrm{dist}_K(u,v)$ is finite, symmetric in $u,v$, and attained by a walk in $K$;
--   2. $d_K(x)=\mathrm{dist}_K(s_0,x)$ for every vertex $x$, and $d_K(s_0)=0$;
--   3. $d_K$ is $1$-Lipschitz along $K$-distances: $$d_K(v)\le d_K(u)+\mathrm{dist}_K(u,v)\quad\text{for all }u,v;$$
--   4. the parent tree $T_K$ (least-numbered tight predecessor of every non-source vertex) is a shortest-path tree of $K$: $T_K\subseteq K$, $T_K$ is connected with $n-1$ edges, and $\mathrm{dist}_{T_K}(s_0,\cdot)=\mathrm{dist}_K(s_0,\cdot)$.
--
--   This is the deterministic graph fact behind Algorithm 1 line 3 and the proof of Lemma 3.1 (Appendix A.1): the computed profile is the exact distance of the round graph and is realized by the retained tree.
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 6, Algorithm 1 line 3; p. 17, Appendix A.1 (Lemma 3.1); mission formalization scope (Bellman–Ford with least tight parent)

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem local_exact {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (s₀ : Fin n)
    (hK : K ⊆ G.edges) (hc : Connected K) :
    (∀ u v, edistance G K u v ≠ ⊤ ∧ edistance G K u v = edistance G K v u ∧
      ∃ p, IsWalk K u v p ∧ pathCost G p = distance G K u v) ∧
    (∀ x, localProfile G K s₀ x = distance G K s₀ x) ∧
    localProfile G K s₀ s₀ = 0 ∧
    (∀ u v, localProfile G K s₀ v ≤ localProfile G K s₀ u + distance G K u v) ∧
    IsShortestTree G K s₀ (shortestTree G K s₀) := by sorry

end PaceSSSP517.Certified
