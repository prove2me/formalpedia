-- Prove2me | Theorems.hex_57.hex_8b.Thm_MetricTSPSublinear_r_net_exists
-- name    : MetricTSPSublinear.r_net_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:03:35.475134+00:00
-- url     : https://prove2.me/theorems/578b5c50-17bb-54cc-bcb1-fc1a4577fb76
-- title:
--   Sections 2.2.1/5.2: $r$-nets exist (maximal $r$-separated sets)
-- statement:
--   The existence of $r$-nets used in the terminal refinement of Azarmehr–Behnezhad (Sections 2.2.1 and 5.2). The paper defines: "An $r$-net refers to a vertex set $N$, such that
--   1. for any vertex $v\in V$, it holds that $d(v,N)\le r$ and
--   2. for any two vertices $u,v\in N$, it holds that $d(u,v)>r$."
--
--   It then remarks: "one can compute an $r$-net greedily using $O(|N|\cdot n)$ queries, by repeatedly adding a vertex $v$ with $d(v,N)>r$ to $N$ and querying all its distances."
--
--   **Setting.** $V$ is a finite set of points in a (pseudo)metric space, and $r\ge0$.
--
--   **Claim.** There is $N\subseteq V$ such that
--
--   1. (covering) every $v\in V$ has some $u\in N$ with $d(v,u)\le r$;
--   2. (separation) any two distinct $u,w\in N$ satisfy $d(u,w)>r$.
--
--   The size bound $|N|=O(\widehat M/r)$ is `net_size_bound`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.2.1 (definition of r-nets, p.5) and Section 5.2 (p.16)

import Mathlib

namespace MetricTSPSublinear

theorem r_net_exists {X : Type} [PseudoMetricSpace X] [DecidableEq X] (V : Finset X) (r : ℝ) (hr : 0 ≤ r) :
    ∃ N ⊆ V, (∀ v ∈ V, ∃ u ∈ N, dist v u ≤ r) ∧ (∀ u ∈ N, ∀ w ∈ N, u ≠ w → r < dist u w) := by sorry

end MetricTSPSublinear
