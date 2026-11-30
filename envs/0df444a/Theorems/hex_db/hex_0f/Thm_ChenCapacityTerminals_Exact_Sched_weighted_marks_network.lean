-- Prove2me | Theorems.hex_db.hex_0f.Thm_ChenCapacityTerminals_Exact_Sched_weighted_marks_network
-- name    : ChenCapacityTerminals.Exact.Sched.weighted_marks_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:49.193074+00:00
-- url     : https://prove2.me/theorems/db0f0bb2-9c9b-5799-bc05-29c047663f11
-- title:
--   Corollary 4.1 mark count on networks: $b(V)/(t_d+1)\le n/d$ for $t_d=\lceil Md/n\rceil$
-- statement:
--   This is the counting step in the proof of Corollary 4.1 of the source, stated for the mission's network type: "Construct $P_d$ using the weighted separator threshold $t_d=\lceil Md/n\rceil$ ... There are at most $b(V)/(t_d+1)\le n/d$ mass-separator marks."
--
--   Let $G$ be a network with $n\ge1$ vertices and size $M=n+m$, let $r$ be a root, and let $b$ be the indegree mass ($b(r)=1$, $b(v)=1+\deg^-(v)$ otherwise). Fix $d\ge1$ and put
--   $$
--   t_d=\Bigl\lceil \frac{Md}{n}\Bigr\rceil .
--   $$
--   Then:
--   1. the mass-to-threshold ratio is at most $n/d$:
--   $$
--   \frac{b(V)}{t_d+1}\le\frac nd ;
--   $$
--   2. consequently, if $k$ disjoint marks each certify mass at least $t_d+1$, so that $k(t_d+1)\le b(V)$, then $kd\le n$, that is, $k\le n/d$.
--
--   **Formalization Note.** $t_d$ is the specification's `separatorThreshold G d`, computed as the natural-number ceiling division $(Md+n-1)/n$, and $b$ is `indegreeMass G r`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Corollary 4.1 and its proof (p. 11): 'construct P_d using the weighted separator threshold t_d = ceil(Md/n)' and 'There are at most b(V)/(t_d + 1) <= n/d mass-separator marks.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem weighted_marks_network (G : Network) (r d : ℕ) (hn : 0 < G.vertices.card) (hd : 0 < d) :
    -- with t_d = ⌈M d / n⌉, the mass bound gives b(V) / (t_d + 1) ≤ n / d ...
    (mass (indegreeMass G r) G.vertices : ℝ) / ((separatorThreshold G d : ℝ) + 1) ≤
      (G.vertices.card : ℝ) / d ∧
    -- ... so k marks, each certifying more than t_d mass, number at most n / d
    ∀ k : ℕ, k * (separatorThreshold G d + 1) ≤ mass (indegreeMass G r) G.vertices →
      k * d ≤ G.vertices.card := by sorry

end ChenCapacityTerminals.Exact.Sched
