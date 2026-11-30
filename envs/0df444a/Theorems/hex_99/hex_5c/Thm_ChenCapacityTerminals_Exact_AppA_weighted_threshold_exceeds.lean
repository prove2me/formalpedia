-- Prove2me | Theorems.hex_99.hex_5c.Thm_ChenCapacityTerminals_Exact_AppA_weighted_threshold_exceeds
-- name    : ChenCapacityTerminals.Exact.AppA.weighted_threshold_exceeds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:15.253442+00:00
-- url     : https://prove2.me/theorems/995c4148-2063-59ce-8793-f0423064c06b
-- title:
--   Appendix A: with $m\ge128F$ and $F\ge2n/3$, the weighted threshold $\lceil(m+n)d/n\rceil$ exceeds $85d>(c+2)b+c$
-- statement:
--   This is the separator-threshold estimate in the proof of Proposition A.1 of the source (Appendix A), stated for the mission's network type: "Its indegree-plus-one mass is $(c+2)b+c<67d$ ... The weighted threshold $\lceil(m+n)d/n\rceil$ exceeds $85d$ because $m\ge128F$. No target vertex can be marked by either separator." In the construction, the $F\ge2n/3$ filler vertices carry a unit circulant with $128$ offsets, so $m\ge128F$.
--
--   Let $G$ be a network with $n\ge1$ vertices and $m$ arc records, let $d\ge1$, and let $F$ be a number with
--   $$
--   F\ge\tfrac23 n,\qquad m\ge128F .
--   $$
--   Let $t_d=\lceil(m+n)d/n\rceil$ be the weighted separator threshold. Then:
--   1. the threshold exceeds $85d$:
--   $$
--   t_d>85d ;
--   $$
--   2. with $c=64$ anchors and clusters of $b=d-1$ vertices, the mass $(c+2)b+c$ of a target cluster branch is below $67d$, and hence below $t_d$.
--
--   **Formalization Note.** $t_d$ is the specification's `separatorThreshold G d`, the natural-number ceiling division $(Md+n-1)/n$ with $M=n+m$ (`G.size`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, proof of Proposition A.1 (p. 14): 'Its indegree-plus-one mass is (c + 2)b + c < 67d ... The weighted threshold ceil((m+n)d/n) exceeds 85d because m >= 128F. No target vertex can be marked by either separator.'; F >= 2n/3 and the 128F circulant arcs from p. 13.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.AppA

theorem weighted_threshold_exceeds (G : Network) (d F : ℕ) (hn : 0 < G.vertices.card) (hd : 0 < d)
    (hF : 2 * G.vertices.card ≤ 3 * F) (hm : 128 * F ≤ G.arcs.length) :
    -- the weighted threshold ⌈(m + n) d / n⌉ exceeds 85 d because m ≥ 128 F and F ≥ 2n/3 ...
    85 * d < separatorThreshold G d ∧
    -- ... so a branch of indegree-plus-one mass (c + 2) b + c, with c = 64 and b = d - 1,
    -- which is below 67 d, stays below the threshold
    (64 + 2) * (d - 1) + 64 < 67 * d ∧ (64 + 2) * (d - 1) + 64 < separatorThreshold G d := by sorry

end ChenCapacityTerminals.Exact.AppA
