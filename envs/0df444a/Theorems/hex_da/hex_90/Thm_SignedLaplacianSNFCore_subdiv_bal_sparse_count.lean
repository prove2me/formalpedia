-- Prove2me | Theorems.hex_da.hex_90.Thm_SignedLaplacianSNFCore_subdiv_bal_sparse_count
-- name    : SignedLaplacianSNFCore.subdiv_bal_sparse_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:16:04.373953+00:00
-- url     : https://prove2.me/theorems/da90a7ae-90e5-5ca8-a0ae-43604a0d857b
-- title:
--   Subdiv bal sparse count: 13. Balanced k-subdivision factor count (sparse regime n - 1 <= m <= 2n - 2)
-- statement:
--   13. Balanced k-subdivision factor count (sparse regime n - 1 <= m <= 2n - 2)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.subdiv_bal_sparse_count` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L71-L73

theorem SignedLaplacianSNFCore.subdiv_bal_sparse_count (n m k : Nat) (hn : 1 <= n)
    (hmn : n - 1 <= m) (hm2 : m + 2 <= 2 * n) :
    (k - 1) * m + (2 * n - 2 - m) + (m + 1 - n) + 1 = n + (k - 1) * m := by sorry
