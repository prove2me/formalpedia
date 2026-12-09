-- Prove2me | Theorems.hex_70.hex_bc.Thm_ThresholdTwinSNFCore_false_twin_dist_balance
-- name    : ThresholdTwinSNFCore.false_twin_dist_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:39:30.271908+00:00
-- url     : https://prove2.me/theorems/70bc7220-1c1e-5bdd-b5d0-8517a1546ec0
-- title:
--   False twin dist balance: 16. False-twin distance 2x2 auxiliary entry balance: 2*(m-1) + 2 = 2*m
-- statement:
--   16. False-twin distance 2x2 auxiliary entry balance: 2*(m-1) + 2 = 2*m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.false_twin_dist_balance` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L139-L141

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.false_twin_dist_balance (m : Int) :
    2 * (m - 1) + 2 = 2 * m := by sorry
