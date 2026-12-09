-- Prove2me | Theorems.hex_9c.hex_f8.Thm_BipyramidDoubleHubConesSNFCore_t16_twin_hub_gap_identities
-- name    : BipyramidDoubleHubConesSNFCore.t16_twin_hub_gap_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:30:31.222376+00:00
-- url     : https://prove2.me/theorems/9cf87534-0fbf-5a6e-9acc-ec4f848fd5f5
-- title:
--   T16 twin hub gap identities (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t16_twin_hub_gap_identities` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L72-L73

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t16_twin_hub_gap_identities (n : Nat) (hn : n >= 4) :
    4 * (n - 4) + 16 = 4 * n := by sorry
