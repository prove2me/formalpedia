-- Prove2me | Theorems.hex_c7.hex_cc.Thm_BipyramidDoubleHubConesSNFCore_t01_cheb_r_values
-- name    : BipyramidDoubleHubConesSNFCore.t01_cheb_r_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:17:38.295842+00:00
-- url     : https://prove2.me/theorems/c7cc63fc-1255-5968-a206-42a2d2262b0a
-- title:
--   T01 cheb r values (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t01_cheb_r_values` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L16-L17

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t01_cheb_r_values :
    chebR 2 = 19 ∧ chebR 3 = 71 ∧ chebR 4 = 265 ∧ chebR 5 = 989 ∧ chebR 7 = 13775 := by sorry
