-- Prove2me | Theorems.hex_75.hex_c0.Thm_F129LineJoinMultipartiteCore_triangular_line_order
-- name    : F129LineJoinMultipartiteCore.triangular_line_order
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:19:53.117829+00:00
-- url     : https://prove2.me/theorems/75c07a00-c995-5a9b-82b8-56c8b52e087c
-- title:
--   Triangular line order: 11. Complete graph K_a line-graph order relation: a*(a-1) + a = a*a
-- statement:
--   11. Complete graph K_a line-graph order relation: a*(a-1) + a = a*a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.triangular_line_order` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L65-L70

theorem F129LineJoinMultipartiteCore.triangular_line_order (a : Nat) (ha : 1 <= a) :
    a * (a - 1) + a = a * a := by sorry
