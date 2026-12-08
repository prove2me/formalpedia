-- Prove2me | Theorems.hex_bd.hex_b9.Thm_RGraphMycielskianSNFCore_rak_order_le
-- name    : RGraphMycielskianSNFCore.rak_order_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:42:33.857932+00:00
-- url     : https://prove2.me/theorems/bdb9e1ac-03d1-5f04-aa82-7632c81e57a0
-- title:
--   Rak order le: 4. R_{a,k}(G) Laplacian order decomposition (c <= n - 1 regime, k >= 2)
-- statement:
--   4. R_{a,k}(G) Laplacian order decomposition (c <= n - 1 regime, k >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.rak_order_le` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L42-L45

theorem RGraphMycielskianSNFCore.rak_order_le (n m k : Nat) (hn : 1 <= n) (hm : n - 1 <= m) (hc : m - (n - 1) <= n - 1) :
    m * (k - 1) + ((n - 1) - (m - (n - 1))) + (m - (n - 1)) + 1 = n + m * (k - 1) := by sorry
