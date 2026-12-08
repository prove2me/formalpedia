-- Prove2me | Theorems.hex_be.hex_de.Thm_F129LineJoinMultipartiteCore_multipartite_adj_dim
-- name    : F129LineJoinMultipartiteCore.multipartite_adj_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:18:43.343409+00:00
-- url     : https://prove2.me/theorems/bedeaf6f-b244-5e86-9331-a7cca43c9dbb
-- title:
--   Multipartite adj dim: 1. Unbalanced multipartite adjacency SNF dimension balance: (a-1) + 1 + (n-a) = n
-- statement:
--   1. Unbalanced multipartite adjacency SNF dimension balance: (a-1) + 1 + (n-a) = n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.multipartite_adj_dim` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L12-L13

theorem F129LineJoinMultipartiteCore.multipartite_adj_dim (n a : Nat) (ha1 : 1 <= a) (han : a <= n) :
    (a - 1) + 1 + (n - a) = n := by sorry
