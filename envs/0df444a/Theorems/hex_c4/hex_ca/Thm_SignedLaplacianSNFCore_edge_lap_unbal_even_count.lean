-- Prove2me | Theorems.hex_c4.hex_ca.Thm_SignedLaplacianSNFCore_edge_lap_unbal_even_count
-- name    : SignedLaplacianSNFCore.edge_lap_unbal_even_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:14:58.970022+00:00
-- url     : https://prove2.me/theorems/c4ca7678-e3ae-51fd-9d93-f663ac14c215
-- title:
--   Edge lap unbal even count: 2. Unbalanced edge-Laplacian (even n) factor count: (n - 2) + 2 + (m - n) = m
-- statement:
--   2. Unbalanced edge-Laplacian (even n) factor count: (n - 2) + 2 + (m - n) = m
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.edge_lap_unbal_even_count` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L21-L22

theorem SignedLaplacianSNFCore.edge_lap_unbal_even_count (n m : Nat) (hn : 2 <= n) (hmn : n <= m) :
    (n - 2) + 2 + (m - n) = m := by sorry
