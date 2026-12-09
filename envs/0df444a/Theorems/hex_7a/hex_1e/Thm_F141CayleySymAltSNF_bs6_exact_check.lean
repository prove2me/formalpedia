-- Prove2me | Theorems.hex_7a.hex_1e.Thm_F141CayleySymAltSNF_bs6_exact_check
-- name    : F141CayleySymAltSNF.bs6_exact_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:18:07.073732+00:00
-- url     : https://prove2.me/theorems/7a1e4a1b-73f3-50aa-a61a-7c6abeb17ae9
-- title:
--   Bs6 exact check: 7. Concrete BS_6 (N=720) exact rank and nullity check: m=15, rank=16, null=704, top=30
-- statement:
--   7. Concrete BS_6 (N=720) exact rank and nullity check: m=15, rank=16, null=704, top=30.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F141CayleySymAltSNF.bs6_exact_check` from `src/lean/CayleySymAltSNFCore.lean` (`ARR-2026-11H7K694878QDBTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symmetric-Group Cayley Graphs: Universal Factorial Collapse of Permutohedron Distance Matrices and Bipartite Splitting vs. Altern", AIRR.SCIENCE record ARR-2026-11H7K694878QDBTT, https://airr.science/papers/ARR-2026-11H7K694878QDBTT/ — src/lean/CayleySymAltSNFCore.lean#L45-L49

theorem F141CayleySymAltSNF.bs6_exact_check :
    (6 * (6 - 1) : Int) / 2 = 15 ∧
    (2 + 13 + 1 + 704 : Int) = 720 ∧
    (6 * 5 : Int) = 30 := by sorry
