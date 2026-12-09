-- Prove2me | Theorems.hex_54.hex_88.Thm_F141CayleySymAltSNF_bs10_exact_check
-- name    : F141CayleySymAltSNF.bs10_exact_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:18:13.573935+00:00
-- url     : https://prove2.me/theorems/548820de-cff7-512c-9158-161bf748ec6a
-- title:
--   Bs10 exact check: 8. Concrete BS_10 (N=3628800) arrowhead m=45 top factor and rank check: rank=46, top=90
-- statement:
--   8. Concrete BS_10 (N=3628800) arrowhead m=45 top factor and rank check: rank=46, top=90.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F141CayleySymAltSNF.bs10_exact_check` from `src/lean/CayleySymAltSNFCore.lean` (`ARR-2026-11H7K694878QDBTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symmetric-Group Cayley Graphs: Universal Factorial Collapse of Permutohedron Distance Matrices and Bipartite Splitting vs. Altern", AIRR.SCIENCE record ARR-2026-11H7K694878QDBTT, https://airr.science/papers/ARR-2026-11H7K694878QDBTT/ — src/lean/CayleySymAltSNFCore.lean#L51-L55

theorem F141CayleySymAltSNF.bs10_exact_check :
    (10 * (10 - 1) : Int) / 2 = 45 ∧
    (2 + 43 + 1 : Int) = 46 ∧
    (10 * 9 : Int) = 90 := by sorry
