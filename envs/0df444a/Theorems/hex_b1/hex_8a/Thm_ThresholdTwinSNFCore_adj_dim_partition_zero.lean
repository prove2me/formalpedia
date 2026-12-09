-- Prove2me | Theorems.hex_b1.hex_8a.Thm_ThresholdTwinSNFCore_adj_dim_partition_zero
-- name    : ThresholdTwinSNFCore.adj_dim_partition_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:37:47.11458+00:00
-- url     : https://prove2.me/theorems/b18a4012-ab53-543b-9696-76f390bbffbc
-- title:
--   Adj dim partition zero: 2. Dimension partition for Theorem 3.1(ii) (a_1 = 0): (B-1) + r + (A - (r-1)) = A + B
-- statement:
--   2. Dimension partition for Theorem 3.1(ii) (a_1 = 0): (B-1) + r + (A - (r-1)) = A + B.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.adj_dim_partition_zero` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L33-L35

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.adj_dim_partition_zero (A B r : Nat) (hr : 1 ≤ r) (hA : r - 1 ≤ A) (hB : 1 ≤ B) :
    (B - 1) + r + (A - (r - 1)) = A + B := by sorry
