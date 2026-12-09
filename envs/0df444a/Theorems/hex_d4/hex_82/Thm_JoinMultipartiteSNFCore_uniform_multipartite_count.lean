-- Prove2me | Theorems.hex_d4.hex_82.Thm_JoinMultipartiteSNFCore_uniform_multipartite_count
-- name    : JoinMultipartiteSNFCore.uniform_multipartite_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:18.599323+00:00
-- url     : https://prove2.me/theorems/d482b36c-d553-5e72-9f2e-f72f28041a60
-- title:
--   Uniform multipartite count: 9. Theorem 3.1(ii): Uniform multipartite K_{m,...,m} (k parts, m >= 3) factor-count check
-- statement:
--   9. Theorem 3.1(ii): Uniform multipartite K_{m,...,m} (k parts, m >= 3) factor-count check.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.uniform_multipartite_count` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L61-L72

theorem JoinMultipartiteSNFCore.uniform_multipartite_count (k m : Nat) (hm : m ≥ 3) :
    k * m = k + k * (m - 2) + k := by sorry
