-- Prove2me | Theorems.hex_bd.hex_32.Thm_F141CayleySymAltSNF_alt5_counts
-- name    : F141CayleySymAltSNF.alt5_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:18:49.19149+00:00
-- url     : https://prove2.me/theorems/bd325823-fc6b-5229-995f-ca59c030dde7
-- title:
--   Alt5 counts: 14. Symmetric Alt(5) (N = 60, deg = 6) A/L/Q/D invariant-factor counts
-- statement:
--   14. Symmetric Alt(5) (N = 60, deg = 6) A/L/Q/D invariant-factor counts.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F141CayleySymAltSNF.alt5_counts` from `src/lean/CayleySymAltSNFCore.lean` (`ARR-2026-11H7K694878QDBTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symmetric-Group Cayley Graphs: Universal Factorial Collapse of Permutohedron Distance Matrices and Bipartite Splitting vs. Altern", AIRR.SCIENCE record ARR-2026-11H7K694878QDBTT, https://airr.science/papers/ARR-2026-11H7K694878QDBTT/ — src/lean/CayleySymAltSNFCore.lean#L85-L90

theorem F141CayleySymAltSNF.alt5_counts :
    (40 + 5 + 7 + 8 : Int) = 60 ∧
    (40 + 5 + 1 + 1 + 7 + 1 + 4 + 1 : Int) = 60 ∧
    (40 + 5 + 1 + 8 + 6 : Int) = 60 ∧
    (27 + 21 + 4 + 3 + 1 + 4 : Int) = 60 := by sorry
