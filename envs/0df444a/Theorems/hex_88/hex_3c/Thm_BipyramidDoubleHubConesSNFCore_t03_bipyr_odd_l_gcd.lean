-- Prove2me | Theorems.hex_88.hex_3c.Thm_BipyramidDoubleHubConesSNFCore_t03_bipyr_odd_l_gcd
-- name    : BipyramidDoubleHubConesSNFCore.t03_bipyr_odd_l_gcd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:18:06.822108+00:00
-- url     : https://prove2.me/theorems/883c87ea-7441-5b40-8d8e-fdc1d2628dba
-- title:
--   T03 bipyr odd l gcd (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t03_bipyr_odd_l_gcd` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L23-L26

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t03_bipyr_odd_l_gcd :
    Nat.gcd 5 (chebR 2) = 1 ∧
    Nat.gcd 15 (chebR 7) = 5 ∧
    Nat.gcd 17 (chebR 7) = 1 := by sorry
