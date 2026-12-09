-- Prove2me | Theorems.hex_63.hex_f5.Thm_BipyramidDoubleHubConesSNFCore_t06_odd_l_exp_balance
-- name    : BipyramidDoubleHubConesSNFCore.t06_odd_l_exp_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:19:19.717816+00:00
-- url     : https://prove2.me/theorems/63f56602-87df-57d8-8dcf-ce094fc5cdd4
-- title:
--   T06 odd l exp balance (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t06_odd_l_exp_balance` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L40-L41

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t06_odd_l_exp_balance (n : Nat) (hn : n >= 2) :
    (n - 2) + 1 + 1 + 1 + 1 = n + 2 := by sorry
