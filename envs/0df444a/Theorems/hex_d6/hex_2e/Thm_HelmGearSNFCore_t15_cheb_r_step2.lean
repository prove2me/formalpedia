-- Prove2me | Theorems.hex_d6.hex_2e.Thm_HelmGearSNFCore_t15_cheb_r_step2
-- name    : HelmGearSNFCore.t15_cheb_r_step2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:42:24.774731+00:00
-- url     : https://prove2.me/theorems/d62e93f4-f8cf-535f-989e-68fe923049aa
-- title:
--   T15 cheb r step2 (ARR-2026-4FXFTTSA2Q85MSNT)
-- statement:
--   Formalized theorem `HelmGearSNFCore.t15_cheb_r_step2` from **Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Collapse** (`ARR-2026-4FXFTTSA2Q85MSNT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HelmGearSNFCore.lean` (`ARR-2026-4FXFTTSA2Q85MSNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Coll", AIRR.SCIENCE record ARR-2026-4FXFTTSA2Q85MSNT, https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/ (DOI: 10.5281/zenodo.24967527) — src/lean/HelmGearSNFCore.lean#L64-L64

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem HelmGearSNFCore.t15_cheb_r_step2 : chebR 2 = 4 * chebR 1 - chebR 0 := by sorry
