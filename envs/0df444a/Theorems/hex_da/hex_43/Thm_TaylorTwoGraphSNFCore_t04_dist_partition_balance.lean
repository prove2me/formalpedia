-- Prove2me | Theorems.hex_da.hex_43.Thm_TaylorTwoGraphSNFCore_t04_dist_partition_balance
-- name    : TaylorTwoGraphSNFCore.t04_dist_partition_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T10:04:35.673293+00:00
-- url     : https://prove2.me/theorems/da435467-55e1-5ee6-aa71-8acab2b83083
-- title:
--   T04 dist partition balance (ARR-2026-5SHVQ7F8K3876RQE)
-- statement:
--   Formalized theorem `TaylorTwoGraphSNFCore.t04_dist_partition_balance` from **Integral Smith Normal Forms of Taylor Graphs and Antipodal Two-Graph Covers: Half-Rank Collapse, Conference Laws, and Order-52 Cospectral Splitting** (`ARR-2026-5SHVQ7F8K3876RQE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TaylorTwoGraphSNFCore.lean` (`ARR-2026-5SHVQ7F8K3876RQE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Taylor Graphs and Antipodal Two-Graph Covers: Half-Rank Collapse, Conference Laws, and Order-52 Cospectral Splitting", AIRR.SCIENCE record ARR-2026-5SHVQ7F8K3876RQE, https://airr.science/papers/ARR-2026-5SHVQ7F8K3876RQE/ â€” src/lean/TaylorTwoGraphSNFCore.lean#L13-L14

theorem TaylorTwoGraphSNFCore.t04_dist_partition_balance (q : Nat) (hq_odd : q % 2 = 1) :
    (q + 3) / 2 + (q - 1) / 2 + 1 + q = 2 * (q + 1) := by sorry
