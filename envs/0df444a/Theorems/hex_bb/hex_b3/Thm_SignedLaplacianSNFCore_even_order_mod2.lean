-- Prove2me | Theorems.hex_bb.hex_b3.Thm_SignedLaplacianSNFCore_even_order_mod2
-- name    : SignedLaplacianSNFCore.even_order_mod2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:15:22.066884+00:00
-- url     : https://prove2.me/theorems/bbb393e6-c0ef-521a-a99d-9b3b09a233f0
-- title:
--   Even order mod2: 6. Even n parity gives (1^{n-2}, 2, 2) branch: 2k is even
-- statement:
--   6. Even n parity gives (1^{n-2}, 2, 2) branch: 2k is even
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.even_order_mod2` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L35-L35

theorem SignedLaplacianSNFCore.even_order_mod2 (k : Nat) : (2 * k) % 2 = 0 := by sorry
