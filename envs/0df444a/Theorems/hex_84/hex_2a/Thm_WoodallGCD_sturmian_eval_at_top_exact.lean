-- Prove2me | Theorems.hex_84.hex_2a.Thm_WoodallGCD_sturmian_eval_at_top_exact
-- name    : WoodallGCD.sturmian_eval_at_top_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:45:54.953316+00:00
-- url     : https://prove2.me/theorems/842a6b28-eba5-540f-aa2a-16a80f4cb971
-- title:
--   Sturmian eval at top exact (ARR-2026-0CFZ83B3E087PTWT)
-- statement:
--   Formalized theorem `WoodallGCD.sturmian_eval_at_top_exact` from **The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture** (`ARR-2026-0CFZ83B3E087PTWT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L854-L860

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.sturmian_eval_at_top_exact :
    1 - minFSturm 4 3 = phiZChain 4 3 ∧
    1 - minFSturm 5 2 = phiZChain 5 2 ∧
    1 - minFSturm 5 3 = phiZChain 5 3 ∧
    1 - minFSturm 6 2 = phiZChain 6 2 ∧
    1 - minFSturm 6 3 = phiZChain 6 3 ∧
    1 - minFSturm 7 2 = phiZChain 7 2 := by sorry
