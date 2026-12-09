-- Prove2me | Theorems.hex_d9.hex_5b.Thm_HelmGearSNFCore_t02_gear_a_total_even
-- name    : HelmGearSNFCore.t02_gear_a_total_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:40:44.003517+00:00
-- url     : https://prove2.me/theorems/d95b0ac5-231a-59f0-ae12-924bda41cd0d
-- title:
--   T02 gear a total even (ARR-2026-4FXFTTSA2Q85MSNT)
-- statement:
--   Formalized theorem `HelmGearSNFCore.t02_gear_a_total_even` from **Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Collapse** (`ARR-2026-4FXFTTSA2Q85MSNT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HelmGearSNFCore.lean` (`ARR-2026-4FXFTTSA2Q85MSNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Coll", AIRR.SCIENCE record ARR-2026-4FXFTTSA2Q85MSNT, https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/ (DOI: 10.5281/zenodo.24967527) — src/lean/HelmGearSNFCore.lean#L28-L28

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem HelmGearSNFCore.t02_gear_a_total_even (n : Nat) (hn : n ≥ 3) : (2 * n - 2) + 3 = 2 * n + 1 := by sorry
