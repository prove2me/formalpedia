-- Prove2me | Theorems.hex_b4.hex_2b.Thm_LexTensorStrongSNFCore_kronecker_rank1_det_id
-- name    : LexTensorStrongSNFCore.kronecker_rank1_det_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:57:54.351981+00:00
-- url     : https://prove2.me/theorems/b42b8132-7c30-53c2-bab0-03b2acfdab6a
-- title:
--   Kronecker rank1 det id: Exact 2x2 block-determinant invariance under the final unimodular step of Theorem 2.1:
-- statement:
--   Exact 2x2 block-determinant invariance under the final unimodular step of Theorem 2.1:
--       (x + y) * (m * x) - (-(m - 1) * x) * (-x) = (x + m * y) * x.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.kronecker_rank1_det_id` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L24-L42

theorem LexTensorStrongSNFCore.kronecker_rank1_det_id (x y m : Int) :
    (x + y) * (m * x) - (-(m - 1) * x) * (-x) = (x + m * y) * x := by sorry
