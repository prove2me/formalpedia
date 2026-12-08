-- Prove2me | Theorems.hex_9d.hex_a7.Thm_F129LineJoinMultipartiteCore_multipartite_aux_pivot_det
-- name    : F129LineJoinMultipartiteCore.multipartite_aux_pivot_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:19:01.516143+00:00
-- url     : https://prove2.me/theorems/9da7120e-1300-5b1a-8b90-15560d2c3d1b
-- title:
--   Multipartite aux pivot det: 4. Unbalanced multipartite 2x2 aux-core Schur determinant identity: d*(m*d) - (-(m-1)*d)*(-d) = d*d
-- statement:
--   4. Unbalanced multipartite 2x2 aux-core Schur determinant identity: d*(m*d) - (-(m-1)*d)*(-d) = d*d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.multipartite_aux_pivot_det` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L27-L37

theorem F129LineJoinMultipartiteCore.multipartite_aux_pivot_det (d m : Int) :
    d * (m * d) - (-(m - 1) * d) * (-d) = d * d := by sorry
