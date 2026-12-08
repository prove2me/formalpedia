-- Prove2me | Theorems.hex_c3.hex_4d.Thm_LexTensorStrongSNFCore_lex_clique_adj_poly
-- name    : LexTensorStrongSNFCore.lex_clique_adj_poly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:58:00.329667+00:00
-- url     : https://prove2.me/theorems/c34d05f2-20bd-5510-9805-a73de0c766b4
-- title:
--   Lex clique adj poly: Adjacency clique-composition specialization (X = -1, Y = a + 1):
-- statement:
--   Adjacency clique-composition specialization (X = -1, Y = a + 1):
--       (-1) + m * (a + 1) = m * a + (m - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.lex_clique_adj_poly` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L44-L49

theorem LexTensorStrongSNFCore.lex_clique_adj_poly (a m : Int) :
    (-1) + m * (a + 1) = m * a + (m - 1) := by sorry
