-- Prove2me | Theorems.hex_c0.hex_67.Thm_BipyramidDoubleHubConesSNFCore_t04_bipyr_even_tau_products
-- name    : BipyramidDoubleHubConesSNFCore.t04_bipyr_even_tau_products
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:18:40.977337+00:00
-- url     : https://prove2.me/theorems/c0677b97-a52c-5050-ba2d-46a38669d0ad
-- title:
--   T04 bipyr even tau products (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t04_bipyr_even_tau_products` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L28-L32

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t04_bipyr_even_tau_products :
    2 * 8 * 24 = 6 * 4 * chebU2 2 ^ 2 ∧
    3 * 15 * 180 = 6 * 6 * chebU2 3 ^ 2 ∧
    4 * 112 * 336 = 6 * 8 * chebU2 4 ^ 2 ∧
    9 * 40545 * 486540 = 6 * 18 * chebU2 9 ^ 2 := by sorry
