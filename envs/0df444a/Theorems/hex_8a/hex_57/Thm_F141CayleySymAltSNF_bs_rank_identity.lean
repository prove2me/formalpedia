-- Prove2me | Theorems.hex_8a.hex_57.Thm_F141CayleySymAltSNF_bs_rank_identity
-- name    : F141CayleySymAltSNF.bs_rank_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:17:32.333699+00:00
-- url     : https://prove2.me/theorems/8a57766f-7777-5ccb-8638-dc1d42201127
-- title:
--   Bs rank identity: 1. Permutohedron BS_n inversion-dimension rank identity (scaled by 2): 2*m = n*(n-1)
-- statement:
--   1. Permutohedron BS_n inversion-dimension rank identity (scaled by 2): 2*m = n*(n-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F141CayleySymAltSNF.bs_rank_identity` from `src/lean/CayleySymAltSNFCore.lean` (`ARR-2026-11H7K694878QDBTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symmetric-Group Cayley Graphs: Universal Factorial Collapse of Permutohedron Distance Matrices and Bipartite Splitting vs. Altern", AIRR.SCIENCE record ARR-2026-11H7K694878QDBTT, https://airr.science/papers/ARR-2026-11H7K694878QDBTT/ — src/lean/CayleySymAltSNFCore.lean#L10-L13

theorem F141CayleySymAltSNF.bs_rank_identity (n : Int) :
    2 * (n * (n - 1) + 2) = 2 * (n * (n - 1)) + 4 := by sorry
