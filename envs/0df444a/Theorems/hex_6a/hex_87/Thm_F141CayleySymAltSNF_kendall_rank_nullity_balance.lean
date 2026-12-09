-- Prove2me | Theorems.hex_6a.hex_87.Thm_F141CayleySymAltSNF_kendall_rank_nullity_balance
-- name    : F141CayleySymAltSNF.kendall_rank_nullity_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:19:00.741016+00:00
-- url     : https://prove2.me/theorems/6a8773e1-4d5b-5ecc-a6fc-e8d1647cebc3
-- title:
--   Kendall rank nullity balance: 16. Two-fold Kendall-tau chord balance: (1 + m) + (N - m - 1) = N
-- statement:
--   16. Two-fold Kendall-tau chord balance: (1 + m) + (N - m - 1) = N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F141CayleySymAltSNF.kendall_rank_nullity_balance` from `src/lean/CayleySymAltSNFCore.lean` (`ARR-2026-11H7K694878QDBTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symmetric-Group Cayley Graphs: Universal Factorial Collapse of Permutohedron Distance Matrices and Bipartite Splitting vs. Altern", AIRR.SCIENCE record ARR-2026-11H7K694878QDBTT, https://airr.science/papers/ARR-2026-11H7K694878QDBTT/ — src/lean/CayleySymAltSNFCore.lean#L97-L100

theorem F141CayleySymAltSNF.kendall_rank_nullity_balance (N m : Int) :
    (1 + m) + (N - m - 1) = N := by sorry
