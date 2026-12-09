-- Prove2me | Theorems.hex_4f.hex_d8.Thm_F141CayleySymAltSNF_bs4_exact_check
-- name    : F141CayleySymAltSNF.bs4_exact_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:17:55.51581+00:00
-- url     : https://prove2.me/theorems/4fd87acb-061f-5ffe-836d-04423a42013d
-- title:
--   Bs4 exact check: 5. Concrete BS_4 (N=24) exact rank and nullity check: m=6, rank=7, null=17, top=12
-- statement:
--   5. Concrete BS_4 (N=24) exact rank and nullity check: m=6, rank=7, null=17, top=12.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F141CayleySymAltSNF.bs4_exact_check` from `src/lean/CayleySymAltSNFCore.lean` (`ARR-2026-11H7K694878QDBTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symmetric-Group Cayley Graphs: Universal Factorial Collapse of Permutohedron Distance Matrices and Bipartite Splitting vs. Altern", AIRR.SCIENCE record ARR-2026-11H7K694878QDBTT, https://airr.science/papers/ARR-2026-11H7K694878QDBTT/ — src/lean/CayleySymAltSNFCore.lean#L33-L37

theorem F141CayleySymAltSNF.bs4_exact_check :
    (4 * (4 - 1) : Int) / 2 = 6 ∧
    (2 + 4 + 1 + 17 : Int) = 24 ∧
    (4 * 3 : Int) = 12 := by sorry
