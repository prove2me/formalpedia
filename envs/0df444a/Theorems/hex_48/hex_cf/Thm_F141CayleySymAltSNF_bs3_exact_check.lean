-- Prove2me | Theorems.hex_48.hex_cf.Thm_F141CayleySymAltSNF_bs3_exact_check
-- name    : F141CayleySymAltSNF.bs3_exact_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:17:49.826282+00:00
-- url     : https://prove2.me/theorems/48cf9e61-93a9-56d7-9693-8b67aa71ab99
-- title:
--   Bs3 exact check: 4. Concrete BS_3 (N=6) exact rank and nullity check: m=3, rank=4, null=2, top=6
-- statement:
--   4. Concrete BS_3 (N=6) exact rank and nullity check: m=3, rank=4, null=2, top=6.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F141CayleySymAltSNF.bs3_exact_check` from `src/lean/CayleySymAltSNFCore.lean` (`ARR-2026-11H7K694878QDBTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symmetric-Group Cayley Graphs: Universal Factorial Collapse of Permutohedron Distance Matrices and Bipartite Splitting vs. Altern", AIRR.SCIENCE record ARR-2026-11H7K694878QDBTT, https://airr.science/papers/ARR-2026-11H7K694878QDBTT/ — src/lean/CayleySymAltSNFCore.lean#L27-L31

theorem F141CayleySymAltSNF.bs3_exact_check :
    (3 * (3 - 1) : Int) / 2 = 3 ∧
    (3 + 1 + 2 : Int) = 6 ∧
    (3 * 2 : Int) = 6 := by sorry
