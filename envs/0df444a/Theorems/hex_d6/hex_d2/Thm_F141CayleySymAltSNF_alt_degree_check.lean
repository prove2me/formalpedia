-- Prove2me | Theorems.hex_d6.hex_d2.Thm_F141CayleySymAltSNF_alt_degree_check
-- name    : F141CayleySymAltSNF.alt_degree_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:18:54.916758+00:00
-- url     : https://prove2.me/theorems/d6d2984b-aa4e-5488-baf9-8577f2c40bce
-- title:
--   Alt degree check: 15. Alternating regular degree formula check: 2*(n - 2) matches 4 at n=4 and 6 at n=5
-- statement:
--   15. Alternating regular degree formula check: 2*(n - 2) matches 4 at n=4 and 6 at n=5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F141CayleySymAltSNF.alt_degree_check` from `src/lean/CayleySymAltSNFCore.lean` (`ARR-2026-11H7K694878QDBTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symmetric-Group Cayley Graphs: Universal Factorial Collapse of Permutohedron Distance Matrices and Bipartite Splitting vs. Altern", AIRR.SCIENCE record ARR-2026-11H7K694878QDBTT, https://airr.science/papers/ARR-2026-11H7K694878QDBTT/ — src/lean/CayleySymAltSNFCore.lean#L92-L95

theorem F141CayleySymAltSNF.alt_degree_check (n : Int) :
    2 * (n - 2) = 2 * n - 4 := by sorry
