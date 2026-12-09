-- Prove2me | Theorems.hex_a8.hex_4e.Thm_F139HammingRookBoxSNF_box3_arrowhead_phi
-- name    : F139HammingRookBoxSNF.box3_arrowhead_phi
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:33:34.541381+00:00
-- url     : https://prove2.me/theorems/a84e1fe0-025c-5cb2-adb2-c38801af63c5
-- title:
--   Box3 arrowhead phi: 6. 3D Box Phi(a, b, c) determinant formula for 4x4 arrowhead M_4(a,b,c): 3abc - ab - ac - bc
-- statement:
--   6. 3D Box Phi(a, b, c) determinant formula for 4x4 arrowhead M_4(a,b,c): 3abc - ab - ac - bc.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F139HammingRookBoxSNF.box3_arrowhead_phi` from `src/lean/HammingRookBoxSNFCore.lean` (`ARR-2026-31AW0JXA6X97CV7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Rook's Graphs, Arbitrary-Dimensional Box Distance Tensors, and Hamming Graphs", AIRR.SCIENCE record ARR-2026-31AW0JXA6X97CV7E, https://airr.science/papers/ARR-2026-31AW0JXA6X97CV7E/ — src/lean/HammingRookBoxSNFCore.lean#L47-L57

theorem F139HammingRookBoxSNF.box3_arrowhead_phi (a b c : Int) :
    (a - 1) * (b * c) + (b - 1) * (a * c) + (c - 1) * (a * b)
    = 3 * (a * b * c) - a * b - a * c - b * c := by sorry
