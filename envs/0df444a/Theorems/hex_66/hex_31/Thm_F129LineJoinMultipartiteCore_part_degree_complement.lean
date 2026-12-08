-- Prove2me | Theorems.hex_66.hex_31.Thm_F129LineJoinMultipartiteCore_part_degree_complement
-- name    : F129LineJoinMultipartiteCore.part_degree_complement
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:19:27.131203+00:00
-- url     : https://prove2.me/theorems/6631eeac-00f7-5dfb-819c-3f29b9fd9bdd
-- title:
--   Part degree complement: 8. False-twin diagonal degree complement: n = m_i + d_i where d_i = n - m_i
-- statement:
--   8. False-twin diagonal degree complement: n = m_i + d_i where d_i = n - m_i.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.part_degree_complement` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L53-L54

theorem F129LineJoinMultipartiteCore.part_degree_complement (n m : Nat) (hm : m <= n) :
    m + (n - m) = n := by sorry
