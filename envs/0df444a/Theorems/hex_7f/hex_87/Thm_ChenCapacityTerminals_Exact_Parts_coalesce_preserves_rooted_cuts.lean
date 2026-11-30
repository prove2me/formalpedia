-- Prove2me | Theorems.hex_7f.hex_87.Thm_ChenCapacityTerminals_Exact_Parts_coalesce_preserves_rooted_cuts
-- name    : ChenCapacityTerminals.Exact.Parts.coalesce_preserves_rooted_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:50:23.052111+00:00
-- url     : https://prove2.me/theorems/7f876903-913b-4806-a56e-6af8422f179a
-- title:
--   Section 2 preprocessing: coalescing gives a simple loopless network without arcs into $r$ and preserves rooted cuts
-- statement:
--   This is the preprocessing at the start of Section 2 on the mission's networks: "Discard loops and zero-capacity arcs, merge parallel arcs with the same ordered endpoints, and for this orientation discard the arcs entering $r$. These operations preserve all rooted cut values."
--
--   Let $G$ be a valid directed multigraph on $V$ with nonnegative capacities, and let $r$ be a root. Let $G'$ be the coalesced network: for every ordered pair $(u,v)$ of distinct vertices with $v\ne r$ and positive total capacity $c(u,v)$, it has a single arc $u\to v$ of capacity $c(u,v)$. Then:
--   1. $G'$ has the same vertex set and is a valid network;
--   2. every arc of $G'$ has distinct endpoints, a head different from $r$, and positive capacity;
--   3. $G'$ has at most one arc per ordered pair;
--   4. every rooted cut is preserved: $f_{G'}(X)=f_G(X)$ for every vertex set $X$ with $r\notin X$.
--
--   **Formalization Note.** $G'$ is the mission's `coalesce G r`, $c(u,v)$ is `weight G {u} {v}`, and $f$ is `cut`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, first paragraph: 'Discard loops and zero-capacity arcs, merge parallel arcs with the same ordered endpoints, and for this orientation discard the arcs entering r. These operations preserve all rooted cut values.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Parts

theorem coalesce_preserves_rooted_cuts (G : Network) (hV : G.Valid) (r : ℕ) :
    -- coalescing keeps the vertex set and yields a valid network ...
    (coalesce G r).vertices = G.vertices ∧ (coalesce G r).Valid ∧
    -- ... without loops, arcs entering r or nonpositive records ...
    (∀ e ∈ (coalesce G r).arcs, e.tail ≠ e.head ∧ e.head ≠ r ∧ 0 < e.capacity) ∧
    -- ... with at most one record per ordered pair ...
    ((coalesce G r).arcs.map fun e => (e.tail, e.head)).Nodup ∧
    -- ... and it preserves every rooted cut value
    ∀ X : Finset ℕ, r ∉ X → cut (coalesce G r) X = cut G X := by sorry

end ChenCapacityTerminals.Exact.Parts
