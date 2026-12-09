-- Prove2me | Theorems.hex_5c.hex_96.Thm_SignedLaplacianSNFCore_edge_lap_bal_count
-- name    : SignedLaplacianSNFCore.edge_lap_bal_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:15:04.838918+00:00
-- url     : https://prove2.me/theorems/5c96433c-78fd-5ae6-b5f0-7a42dcaad69c
-- title:
--   Edge lap bal count: 3. Balanced edge-Laplacian factor count: (n - 2) + 1 + (m + 1 - n) = m
-- statement:
--   3. Balanced edge-Laplacian factor count: (n - 2) + 1 + (m + 1 - n) = m
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.edge_lap_bal_count` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L25-L26

theorem SignedLaplacianSNFCore.edge_lap_bal_count (n m : Nat) (hn : 2 <= n) (hmn : n - 1 <= m) :
    (n - 2) + 1 + (m + 1 - n) = m := by sorry
