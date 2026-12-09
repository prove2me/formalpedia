-- Prove2me | Theorems.hex_65.hex_dc.Thm_F139HammingRookBoxSNF_rook_laplacian_count
-- name    : F139HammingRookBoxSNF.rook_laplacian_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:33:04.161555+00:00
-- url     : https://prove2.me/theorems/65dc8abe-8070-5d75-a644-71a98849c7ff
-- title:
--   Rook laplacian count: 1. Rook's graph L(K_m [] K_n) total vertex-count SNF factor decomposition (2 <= m <= n)
-- statement:
--   1. Rook's graph L(K_m [] K_n) total vertex-count SNF factor decomposition (2 <= m <= n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F139HammingRookBoxSNF.rook_laplacian_count` from `src/lean/HammingRookBoxSNFCore.lean` (`ARR-2026-31AW0JXA6X97CV7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Rook's Graphs, Arbitrary-Dimensional Box Distance Tensors, and Hamming Graphs", AIRR.SCIENCE record ARR-2026-31AW0JXA6X97CV7E, https://airr.science/papers/ARR-2026-31AW0JXA6X97CV7E/ — src/lean/HammingRookBoxSNFCore.lean#L10-L13

theorem F139HammingRookBoxSNF.rook_laplacian_count (m n : Int) :
    (m + n - 2) + (m * n - 2 * m - 2 * n + 5) + (m - 2) + (n - m) + (m - 2) + 1 = m * n := by sorry
