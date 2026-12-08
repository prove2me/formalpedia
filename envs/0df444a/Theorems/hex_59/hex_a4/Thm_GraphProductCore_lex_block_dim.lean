-- Prove2me | Theorems.hex_59.hex_a4.Thm_GraphProductCore_lex_block_dim
-- name    : GraphProductCore.lex_block_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T11:46:26.423372+00:00
-- url     : https://prove2.me/theorems/59a4eeab-bc5b-54b0-acbf-6b262cf67e4b
-- title:
--   Lex block dim: 4. Lexicographic product G[H] block-triangular dimension balance: n + n*(m - 1) = n*m (m >= 1)
-- statement:
--   4. Lexicographic product G[H] block-triangular dimension balance: n + n*(m - 1) = n*m (m >= 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.lex_block_dim` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L35-L42

theorem GraphProductCore.lex_block_dim (n m : Nat) (hm : 1 ≤ m) :
    n + n * (m - 1) = n * m := by sorry
