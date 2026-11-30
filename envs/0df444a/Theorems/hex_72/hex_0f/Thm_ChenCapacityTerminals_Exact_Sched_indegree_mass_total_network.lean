-- Prove2me | Theorems.hex_72.hex_0f.Thm_ChenCapacityTerminals_Exact_Sched_indegree_mass_total_network
-- name    : ChenCapacityTerminals.Exact.Sched.indegree_mass_total_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:04.726052+00:00
-- url     : https://prove2.me/theorems/720fb1e2-bd08-5678-ab65-4b441d961f83
-- title:
--   Indegree mass on networks: $b(V)\le n+m=M$, with equality when every arc enters a nonroot vertex
-- statement:
--   This is the mass bound at the start of Section 4 of the source, stated for the mission's network type and its specification mass `indegreeMass`: "Set $M=m+n$ and fix an orientation and root. ... At each nonroot use the integer mass $b(v)=1+\deg^-(v)$, measured in this original orientation. Take $b(r)=1$. Then $b(V)\le M$."
--
--   Let $G$ be a network with vertex set $V$, $n=|V|$ vertices and $m$ arc records, so that its size is $M=n+m$. Fix a root $r$, and let $b$ be the indegree mass:
--   $$
--   b(r)=1,\qquad b(v)=1+\deg^-(v)\quad(v\ne r),
--   $$
--   where $\deg^-(v)$ is the number of arc records with head $v$. Then:
--   1. the total mass is at most the size,
--   $$
--   b(V)=\sum_{v\in V}b(v)\le n+m=M ;
--   $$
--   2. if every arc has its head in $V\setminus\{r\}$ (for instance after the arcs entering the root are discarded), then $b(V)=M$ exactly.
--
--   The bound is what makes the weighted separator threshold $t_d=\lceil Md/n\rceil$ of Corollary 4.1 produce at most $b(V)/(t_d+1)\le n/d$ marks.
--
--   **Formalization Note.** The total is `mass (indegreeMass G r) G.vertices` and the size is `G.size = G.vertices.card + G.arcs.length`. The abstract counting version is `ChenCapacityTerminals.Exact.Sched.indegree_mass_total`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 'Exact conditioning by probing and pinning', first paragraph (p. 11): 'At each nonroot use the integer mass b(v) = 1 + deg^-(v), measured in this original orientation. Take b(r) = 1. Then b(V) <= M.'; used in the proof of Corollary 4.1.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem indegree_mass_total_network (G : Network) (r : ℕ) :
    -- the indegree mass b(r) = 1, b(v) = 1 + deg⁻(v) at the nonroots satisfies b(V) ≤ n + m = M ...
    mass (indegreeMass G r) G.vertices ≤ G.size ∧
    -- ... with equality once every arc head is a vertex other than r (arcs into r discarded)
    ((∀ e ∈ G.arcs, e.head ∈ G.vertices ∧ e.head ≠ r) →
      mass (indegreeMass G r) G.vertices = G.size) := by sorry

end ChenCapacityTerminals.Exact.Sched
