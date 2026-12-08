-- Prove2me | Theorems.hex_9e.hex_37.Thm_F129LineJoinMultipartiteCore_cone_L_apex_det
-- name    : F129LineJoinMultipartiteCore.cone_L_apex_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:23:00.387488+00:00
-- url     : https://prove2.me/theorems/9e371bf1-e6cd-5c04-8974-fd4a8308a81e
-- title:
--   Cone L apex det
-- statement:
--   16. Exact 2x2 apex determinant of reduced Laplacian cone M_L(G, r): (n + r - 1)*(r*(n + r)) - (-(r - 1)*(n + r))*(-(n + r)) = n*(n + r).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.cone_L_apex_det` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L105-L114

theorem F129LineJoinMultipartiteCore.cone_L_apex_det (n r : Int) :
    (n + r - 1) * (r * (n + r)) - (-(r - 1) * (n + r)) * (-(n + r)) = n * (n + r) := by sorry
