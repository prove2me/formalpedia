-- Prove2me | Theorems.hex_c9.hex_66.Thm_ChenCapacityTerminals_Exact_Oracle_depth_block_resources
-- name    : ChenCapacityTerminals.Exact.Oracle.depth_block_resources
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:22:24.419373+00:00
-- url     : https://prove2.me/theorems/c96613d1-6f7f-511b-adcc-f8bfef9cc76f
-- title:
--   One depth packs into $\le 1+S/n$ oracle blocks, each with $\le 2n$ vertices and $\le 2M$ arcs
-- statement:
--   This combines the two resource claims about the packing of one recursion depth in Section 4 of the source (resource-bound paragraph): "Close a block of queries whenever its cumulative normalized size first reaches $n$ ... A block has $O(n)$ vertices and $O(M)$ arcs. ... If a depth uses normalized size $S$, it requires $O(1+S/n)$ blocks."
--
--   Let $n\ge1$ and $M\ge1$, and let $s(H)=|V(H)|+(n/M)|E(H)|$ be the normalized size. Let $H_1,\dots,H_q$ be the queries of one depth, each with $s(H_j)\le n$, and let $S=\sum_j s(H_j)$. Then the list can be cut into consecutive blocks $B_1,\dots,B_\ell$ (their concatenation is exactly $H_1,\dots,H_q$) such that:
--   1. the number of blocks satisfies $\ell\le 1+S/n$;
--   2. every block has at most $2n$ vertices and at most $2M$ arcs in total:
--   $$
--   \sum_{H\in B_i}|V(H)|\le 2n,\qquad \sum_{H\in B_i}|E(H)|\le 2M .
--   $$
--
--   So each block can be served by one oracle call on a network with $O(n)$ vertices and $O(M)$ arcs, and a depth of normalized size $S$ needs $O(1+S/n)$ such calls.
--
--   **Formalization Note.** $s$ is the mission's `normalizedSize n M`, and the blocks are a `List (List Network)` whose `flatten` is the query list.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, resource-bound paragraph: 'A block has O(n) vertices and O(M) arcs ... If a depth uses normalized size S, it requires O(1 + S/n) blocks.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem depth_block_resources (n M : ℕ) (hn : 0 < n) (hM : 0 < M) (Hs : List Network)
    (hsmall : ∀ H ∈ Hs, normalizedSize n M H ≤ n) :
    ∃ blocks : List (List Network),
      blocks.flatten = Hs ∧
      (blocks.length : ℝ) ≤ 1 + (Hs.map (normalizedSize n M)).sum / n ∧
      ∀ B ∈ blocks,
        (B.map fun H => (H.vertices.card : ℝ)).sum ≤ 2 * n ∧
        (B.map fun H => (H.arcs.length : ℝ)).sum ≤ 2 * M := by sorry

end ChenCapacityTerminals.Exact.Oracle
