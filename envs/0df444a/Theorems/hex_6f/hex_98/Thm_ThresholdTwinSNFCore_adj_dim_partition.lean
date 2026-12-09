-- Prove2me | Theorems.hex_6f.hex_98.Thm_ThresholdTwinSNFCore_adj_dim_partition
-- name    : ThresholdTwinSNFCore.adj_dim_partition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:37:35.578143+00:00
-- url     : https://prove2.me/theorems/6f9886a6-954b-5397-bd07-a390fd858733
-- title:
--   Adj dim partition: 1. Dimension partition for Theorem 3.1(i): B + r + (A - r) = A + B
-- statement:
--   1. Dimension partition for Theorem 3.1(i): B + r + (A - r) = A + B.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.adj_dim_partition` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L29-L31

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.adj_dim_partition (A B r : Nat) (h : r ≤ A) :
    B + r + (A - r) = A + B := by sorry
