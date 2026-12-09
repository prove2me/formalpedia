-- Prove2me | Theorems.hex_d4.hex_74.Thm_BipyramidDoubleHubConesSNFCore_t09_bipyr_d_4m_balance
-- name    : BipyramidDoubleHubConesSNFCore.t09_bipyr_d_4m_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:27:15.712693+00:00
-- url     : https://prove2.me/theorems/d474efa7-b19f-583f-9fac-414ed9e040c9
-- title:
--   T09 bipyr d 4m balance (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t09_bipyr_d_4m_balance` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L49-L50

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t09_bipyr_d_4m_balance (n : Nat) (hn : n >= 2) :
    (n - 2) + 2 + 1 + 1 = n + 2 := by sorry
