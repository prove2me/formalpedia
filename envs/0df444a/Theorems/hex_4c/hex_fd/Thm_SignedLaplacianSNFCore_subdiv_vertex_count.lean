-- Prove2me | Theorems.hex_4c.hex_fd.Thm_SignedLaplacianSNFCore_subdiv_vertex_count
-- name    : SignedLaplacianSNFCore.subdiv_vertex_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:15:40.348224+00:00
-- url     : https://prove2.me/theorems/4cfd5a97-9970-5880-8a34-a0e37f4b1b02
-- title:
--   Subdiv vertex count: 9. Signed k-subdivision vertex count decomposition: n + (k - 1)*m = (k - 2)*m + (m + n) for k >= 2
-- statement:
--   9. Signed k-subdivision vertex count decomposition: n + (k - 1)*m = (k - 2)*m + (m + n) for k >= 2
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.subdiv_vertex_count` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L46-L50

theorem SignedLaplacianSNFCore.subdiv_vertex_count (n m k : Nat) (hk : 2 <= k) :
    n + (k - 1) * m = (k - 2) * m + (m + n) := by sorry
