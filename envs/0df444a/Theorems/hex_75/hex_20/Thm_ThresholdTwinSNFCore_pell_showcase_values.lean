-- Prove2me | Theorems.hex_75.hex_20.Thm_ThresholdTwinSNFCore_pell_showcase_values
-- name    : ThresholdTwinSNFCore.pell_showcase_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:38:24.879268+00:00
-- url     : https://prove2.me/theorems/752069ab-a8fe-5ec3-a862-c0b05f5a532a
-- title:
--   Pell showcase values: 7. Exact Pell values P(0)=0, P(1)=1, P(5)=29, P(7)=169
-- statement:
--   7. Exact Pell values P(0)=0, P(1)=1, P(5)=29, P(7)=169.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.pell_showcase_values` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L58-L61

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.pell_showcase_values :
    pell 0 = 0 ∧ pell 1 = 1 ∧ pell 5 = 29 ∧ pell 7 = 169 := by sorry
