-- Prove2me | Theorems.hex_65.hex_1f.Thm_BipyramidDoubleHubConesSNFCore_t02_cheb_u2_values
-- name    : BipyramidDoubleHubConesSNFCore.t02_cheb_u2_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:17:47.52827+00:00
-- url     : https://prove2.me/theorems/651fed28-82d2-589a-ad4d-3d71fc20ce0c
-- title:
--   T02 cheb u2 values (ARR-2026-58NV6BDY159NQBNS)
-- statement:
--   Formalized theorem `BipyramidDoubleHubConesSNFCore.t02_cheb_u2_values` from **Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Single-Edge Distance Collapse** (`ARR-2026-58NV6BDY159NQBNS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BipyramidDoubleHubConesSNFCore.lean` (`ARR-2026-58NV6BDY159NQBNS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Cycle Bipyramids 2K_1 v C_n and Double-Hub Cycle Cones K_2 v C_n: Chebyshev R_k/U_{m-1}(2) Critical Groups and Sing", AIRR.SCIENCE record ARR-2026-58NV6BDY159NQBNS, https://airr.science/papers/ARR-2026-58NV6BDY159NQBNS/ â€” src/lean/BipyramidDoubleHubConesSNFCore.lean#L19-L21

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem BipyramidDoubleHubConesSNFCore.t02_cheb_u2_values :
    chebU2 2 = 4 ∧ chebU2 3 = 15 ∧ chebU2 4 = 56 ∧ chebU2 5 = 209 ∧
    chebU2 6 = 780 ∧ chebU2 7 = 2911 ∧ chebU2 8 = 10864 ∧ chebU2 9 = 40545 := by sorry
