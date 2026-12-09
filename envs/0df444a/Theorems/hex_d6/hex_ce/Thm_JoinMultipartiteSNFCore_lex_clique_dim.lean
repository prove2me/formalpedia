-- Prove2me | Theorems.hex_d6.hex_ce.Thm_JoinMultipartiteSNFCore_lex_clique_dim
-- name    : JoinMultipartiteSNFCore.lex_clique_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:59.923961+00:00
-- url     : https://prove2.me/theorems/d6ce88dc-0c3a-5217-be99-998b8de4de00
-- title:
--   Lex clique dim: 16. Theorem 5.1(i): Lexicographic clique blow-up G[K_m] dimension split
-- statement:
--   16. Theorem 5.1(i): Lexicographic clique blow-up G[K_m] dimension split.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.lex_clique_dim` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L156-L163

theorem JoinMultipartiteSNFCore.lex_clique_dim (n m : Nat) (hm : m ≥ 1) :
    n * (m - 1) + n = n * m := by sorry
