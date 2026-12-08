-- Prove2me | Theorems.hex_a1.hex_fb.Thm_FrontierF131_tree_lca_incidence_step
-- name    : FrontierF131.tree_lca_incidence_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:45:01.528085+00:00
-- url     : https://prove2.me/theorems/a1fb3b76-fdae-578a-b501-e366d67d8555
-- title:
--   Tree lca incidence step: 11. Tree root-distance edge-incidence algebra:
-- statement:
--   11. Tree root-distance edge-incidence algebra:
--       when v has parent p and common ancestor w has depth d, depth(u)+depth(v)-2*depth(lca) telescoping step.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.tree_lca_incidence_step` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L91-L95

theorem FrontierF131.tree_lca_incidence_step (d_p d_w : Int) :
    ((d_p + 1) - d_p) = (1 : Int) ∧ (d_w - d_w) = (0 : Int) := by sorry
