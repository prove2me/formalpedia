-- Prove2me | Theorems.hex_97.hex_fb.Thm_SignedLaplacianSNFCore_prefix_bound_from_corank
-- name    : SignedLaplacianSNFCore.prefix_bound_from_corank
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:15:28.020092+00:00
-- url     : https://prove2.me/theorems/97fbd105-473a-582e-a805-11c28396296f
-- title:
--   Prefix bound from corank: 7. Pure-2-power prefix length bound: if r <= m - n and m <= 2n, then 2n - m <= n - r
-- statement:
--   7. Pure-2-power prefix length bound: if r <= m - n and m <= 2n, then 2n - m <= n - r
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.prefix_bound_from_corank` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L38-L39

theorem SignedLaplacianSNFCore.prefix_bound_from_corank (n m r : Nat) (hmn : n <= m) (hm2 : m <= 2 * n)
    (hr : r <= m - n) : 2 * n - m <= n - r := by sorry
