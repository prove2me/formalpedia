-- Prove2me | Theorems.hex_d6.hex_b3.Thm_F129LineJoinMultipartiteCore_line_nullity_split
-- name    : F129LineJoinMultipartiteCore.line_nullity_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:19:07.053994+00:00
-- url     : https://prove2.me/theorems/d6b3433d-42d9-58eb-8dfb-526de0a41e4b
-- title:
--   Line nullity split: 5. Line-graph nullity deficit for connected/general graphs with m >= n: (m - n) + n = m
-- statement:
--   5. Line-graph nullity deficit for connected/general graphs with m >= n: (m - n) + n = m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.line_nullity_split` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L40-L41

theorem F129LineJoinMultipartiteCore.line_nullity_split (n m : Nat) (h : n <= m) :
    (m - n) + n = m := by sorry
