-- Prove2me | Theorems.hex_86.hex_17.Thm_RGraphMycielskianSNFCore_mycielskian_clique_div
-- name    : RGraphMycielskianSNFCore.mycielskian_clique_div
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:44:32.410566+00:00
-- url     : https://prove2.me/theorems/86176188-023f-503e-87a0-408a8ce26f2c
-- title:
--   Mycielskian clique div: 14. Divisibility chain for M_r(K_n): (n - 1) | n * (n - 1)
-- statement:
--   14. Divisibility chain for M_r(K_n): (n - 1) | n * (n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.mycielskian_clique_div` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L119-L122

theorem RGraphMycielskianSNFCore.mycielskian_clique_div (n : Nat) :
    (n - 1) ∣ n * (n - 1) := by sorry
