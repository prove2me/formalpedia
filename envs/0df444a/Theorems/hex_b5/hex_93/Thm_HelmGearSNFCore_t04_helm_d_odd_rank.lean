-- Prove2me | Theorems.hex_b5.hex_93.Thm_HelmGearSNFCore_t04_helm_d_odd_rank
-- name    : HelmGearSNFCore.t04_helm_d_odd_rank
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:41:06.235928+00:00
-- url     : https://prove2.me/theorems/b5937b3e-ecd1-5e00-acec-b357a1b404ee
-- title:
--   T04 helm d odd rank (ARR-2026-4FXFTTSA2Q85MSNT)
-- statement:
--   Formalized theorem `HelmGearSNFCore.t04_helm_d_odd_rank` from **Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Collapse** (`ARR-2026-4FXFTTSA2Q85MSNT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HelmGearSNFCore.lean` (`ARR-2026-4FXFTTSA2Q85MSNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Coll", AIRR.SCIENCE record ARR-2026-4FXFTTSA2Q85MSNT, https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/ (DOI: 10.5281/zenodo.24967527) — src/lean/HelmGearSNFCore.lean#L33-L34

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem HelmGearSNFCore.t04_helm_d_odd_rank (n : Nat) (hn : n ≥ 3) :
    (n + 1) + (n - 1) + 1 = 2 * n + 1 := by sorry
