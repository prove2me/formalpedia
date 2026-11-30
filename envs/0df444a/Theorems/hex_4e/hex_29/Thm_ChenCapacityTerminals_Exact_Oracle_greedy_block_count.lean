-- Prove2me | Theorems.hex_4e.hex_29.Thm_ChenCapacityTerminals_Exact_Oracle_greedy_block_count
-- name    : ChenCapacityTerminals.Exact.Oracle.greedy_block_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:15:23.723797+00:00
-- url     : https://prove2.me/theorems/4e29063f-4de0-461a-a6d7-59cba4aab72c
-- title:
--   Greedy packing: queries of total normalized size $S$ fit in at most $1+S/n$ blocks of size $\le 2n$
-- statement:
--   This is the block-count bound for packing oracle calls in Section 4 of the source (resource-bound paragraph): "Queries at that depth are independent and each has normalized size $O(n)$ even before packing. Close a block of queries whenever its cumulative normalized size first reaches $n$, also closing a final partial block at the end of the depth. ... If a depth uses normalized size $S$, it requires $O(1+S/n)$ blocks."
--
--   Let $n\ge1$ and $M$ be natural numbers, and measure networks by the normalized size $s(H)=|V(H)|+(n/M)|E(H)|$. Let $H_1,\dots,H_q$ be the list of queries of one depth, each with $s(H_j)\le n$, and let
--   $$
--   S=\sum_{j=1}^{q}s(H_j)
--   $$
--   be the total normalized size. Then the list can be cut into consecutive blocks $B_1,\dots,B_\ell$ (their concatenation is exactly $H_1,\dots,H_q$) such that:
--   1. every block has total normalized size $\sum_{H\in B_i}s(H)\le 2n$;
--   2. the number of blocks satisfies
--   $$
--   \ell\le 1+\frac{S}{n}.
--   $$
--
--   Combined with the per-block vertex and arc bounds, this gives the $O(1+S/n)$ oracle calls with $O(n)$ vertices and $O(M)$ arcs each.
--
--   **Formalization Note.** $s$ is the mission's `normalizedSize n M`, and the blocks are a `List (List Network)` whose `flatten` is the query list.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, resource-bound paragraph: 'Close a block of queries whenever its cumulative normalized size first reaches n ... If a depth uses normalized size S, it requires O(1 + S/n) blocks.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem greedy_block_count (n M : ℕ) (hn : 0 < n) (Hs : List Network)
    (hsmall : ∀ H ∈ Hs, normalizedSize n M H ≤ n) :
    ∃ blocks : List (List Network),
      blocks.flatten = Hs ∧
      (∀ B ∈ blocks, (B.map (normalizedSize n M)).sum ≤ 2 * n) ∧
      (blocks.length : ℝ) ≤ 1 + (Hs.map (normalizedSize n M)).sum / n := by sorry

end ChenCapacityTerminals.Exact.Oracle
