-- Prove2me | Theorems.hex_68.hex_75.Thm_P06JoinRankTheorem
-- name    : P06JoinRankTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:20:53.663375+00:00
-- url     : https://prove2.me/theorems/6875f77c-5031-5871-a9f7-8a767d44ef0d
-- title:
--   Exact evaluation rank and separation rank of positive bipartite clauses over every field
-- statement:
--   For a finite bipartite graph, form the conjunction of $x_i\lor y_j$ over its edges. Over every field the rank of its two-block truth matrix is exactly the number of distinct unions of left neighborhoods, including the empty union. This is also the least number of products of a left polynomial and a right polynomial whose sum agrees with that conjunction on the Boolean cube. No degree bound is imposed on the factors.
-- source:
--   P06, exact join rank by distinct union neighborhoods, 12 December 2026, 07:29 UTC.

import Definitions.hex_d8.hex_fd.Def_P06JoinRank

theorem P06JoinRankTheorem : ∀ (K L R : Type) [Field K] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (N : L → Finset R),
    (P06JoinRank.join K N).rank = (P06JoinRank.family N).card ∧
    IsLeast {d | P06JoinRank.Products K N d} (P06JoinRank.family N).card := by sorry
