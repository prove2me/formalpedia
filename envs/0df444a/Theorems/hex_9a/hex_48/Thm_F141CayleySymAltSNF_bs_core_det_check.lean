-- Prove2me | Theorems.hex_9a.hex_48.Thm_F141CayleySymAltSNF_bs_core_det_check
-- name    : F141CayleySymAltSNF.bs_core_det_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:17:43.994218+00:00
-- url     : https://prove2.me/theorems/9a483387-9945-59fd-b9e8-6f17f84fc491
-- title:
--   Bs core det check: 3. Arrowhead core determinant formula for A_{m+1}: -(m) * (-2)^{m-1} check for n = 3..6 (m in {3,6,10,15})
-- statement:
--   3. Arrowhead core determinant formula for A_{m+1}: -(m) * (-2)^{m-1} check for n = 3..6 (m in {3,6,10,15}).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F141CayleySymAltSNF.bs_core_det_check` from `src/lean/CayleySymAltSNFCore.lean` (`ARR-2026-11H7K694878QDBTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symmetric-Group Cayley Graphs: Universal Factorial Collapse of Permutohedron Distance Matrices and Bipartite Splitting vs. Altern", AIRR.SCIENCE record ARR-2026-11H7K694878QDBTT, https://airr.science/papers/ARR-2026-11H7K694878QDBTT/ — src/lean/CayleySymAltSNFCore.lean#L20-L25

theorem F141CayleySymAltSNF.bs_core_det_check :
    ((-3 : Int) * 4 = -12) ∧
    ((-6 : Int) * (-32) = 192) ∧
    ((-10 : Int) * (-512) = 5120) ∧
    ((-15 : Int) * 16384 = -245760) := by sorry
