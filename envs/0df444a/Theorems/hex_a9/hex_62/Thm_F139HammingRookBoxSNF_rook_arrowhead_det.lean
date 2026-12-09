-- Prove2me | Theorems.hex_a9.hex_62.Thm_F139HammingRookBoxSNF_rook_arrowhead_det
-- name    : F139HammingRookBoxSNF.rook_arrowhead_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:33:22.56355+00:00
-- url     : https://prove2.me/theorems/a9623a85-23cd-53a3-83a0-25f33766437a
-- title:
--   Rook arrowhead det: 4. Rook's graph Phi(m, n) identity: 2*m*n - m - n equals determinant of 3x3 arrowhead M_3(m,n)
-- statement:
--   4. Rook's graph Phi(m, n) identity: 2*m*n - m - n equals determinant of 3x3 arrowhead M_3(m,n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F139HammingRookBoxSNF.rook_arrowhead_det` from `src/lean/HammingRookBoxSNFCore.lean` (`ARR-2026-31AW0JXA6X97CV7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Rook's Graphs, Arbitrary-Dimensional Box Distance Tensors, and Hamming Graphs", AIRR.SCIENCE record ARR-2026-31AW0JXA6X97CV7E, https://airr.science/papers/ARR-2026-31AW0JXA6X97CV7E/ — src/lean/HammingRookBoxSNFCore.lean#L28-L40

theorem F139HammingRookBoxSNF.rook_arrowhead_det (m n : Int) :
    -(m - 1) * (-n) - (n - 1) * (-m) = 2 * (m * n) - m - n := by sorry
