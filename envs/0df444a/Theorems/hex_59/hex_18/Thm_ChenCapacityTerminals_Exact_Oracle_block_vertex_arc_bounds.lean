-- Prove2me | Theorems.hex_59.hex_18.Thm_ChenCapacityTerminals_Exact_Oracle_block_vertex_arc_bounds
-- name    : ChenCapacityTerminals.Exact.Oracle.block_vertex_arc_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:35:41.329374+00:00
-- url     : https://prove2.me/theorems/5918e3bf-d86b-54f6-92dc-c607acf2eb5e
-- title:
--   Section 4.1: a closed query block has $O(n)$ vertices and $O(M)$ arcs
-- statement:
--   This is the block accounting of Section 4.1 of the source ("Counting full-size oracle calls"), on the mission's networks: "Queries at that depth are independent and each has normalized size $O(n)$ even before packing. Close a block of queries whenever its cumulative normalized size first reaches $n$ ... A block has $O(n)$ vertices and $O(M)$ arcs."
--
--   Fix positive integers $n$ and $M$. Measure a network $H$ by its normalized size
--   $$
--   s(H)=|V(H)|+\frac nM\,|E(H)| .
--   $$
--   Let $H_1,\dots,H_k$ be a block of query networks and let $c\ge0$. Suppose:
--   1. every query has $s(H_i)\le cn$;
--   2. the block was closed when its cumulative normalized size first reached $n$, that is, $\sum_{i<k}s(H_i)<n$.
--
--   Then the block has fewer than $(1+c)n$ vertices and fewer than $(1+c)M$ arcs in total:
--   $$
--   \sum_{i=1}^k |V(H_i)|<(1+c)\,n,\qquad \sum_{i=1}^k |E(H_i)|<(1+c)\,M .
--   $$
--   So a packed oracle call on a block meets both the vertex limit $O(n)$ and the arc limit $O(M)$ of the black-box flow model.
--
--   **Formalization Note.** $s$ is the mission's `normalizedSize n M`, and the block is a list of `Network`s.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1 'Counting full-size oracle calls', second paragraph: 'Close a block of queries whenever its cumulative normalized size first reaches n ... A block has O(n) vertices and O(M) arcs.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem block_vertex_arc_bounds (n M : ℕ) (hn : 0 < n) (hM : 0 < M) (c : ℝ) (hc : 0 ≤ c) (Hs : List Network)
    -- every query in the block has normalized size at most c n ...
    (hsmall : ∀ H ∈ Hs, normalizedSize n M H ≤ c * n)
    -- ... and the block was closed when its cumulative normalized size first reached n
    (hfirst : (Hs.dropLast.map (normalizedSize n M)).sum < n) :
    -- then the block has fewer than (1 + c) n vertices and fewer than (1 + c) M arcs in total
    ((Hs.map fun H => H.vertices.card).sum : ℝ) < (1 + c) * n ∧
      ((Hs.map fun H => H.arcs.length).sum : ℝ) < (1 + c) * M := by sorry

end ChenCapacityTerminals.Exact.Oracle
