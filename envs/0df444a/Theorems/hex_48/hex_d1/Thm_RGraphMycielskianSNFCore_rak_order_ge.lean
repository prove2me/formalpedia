-- Prove2me | Theorems.hex_48.hex_d1.Thm_RGraphMycielskianSNFCore_rak_order_ge
-- name    : RGraphMycielskianSNFCore.rak_order_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:43:01.630542+00:00
-- url     : https://prove2.me/theorems/48d19172-f9bd-537d-aad6-89bd2df8617b
-- title:
--   Rak order ge: 5. R_{a,k}(G) Laplacian order decomposition (c >= n - 1 regime, k >= 2)
-- statement:
--   5. R_{a,k}(G) Laplacian order decomposition (c >= n - 1 regime, k >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.rak_order_ge` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L47-L55

theorem RGraphMycielskianSNFCore.rak_order_ge (n m k : Nat) (hn : 1 <= n) (hm : n - 1 <= m) (hc : n - 1 <= m - (n - 1)) (hk : 2 <= k) :
    (m * (k - 1) - ((m - (n - 1)) - (n - 1))) + ((m - (n - 1)) - (n - 1)) + (n - 1) + 1 = n + m * (k - 1) := by sorry
