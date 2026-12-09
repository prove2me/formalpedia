-- Prove2me | Theorems.hex_7f.hex_4f.Thm_HelmGearSNFCore_t05_helm_d_even_rank
-- name    : HelmGearSNFCore.t05_helm_d_even_rank
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:41:14.764121+00:00
-- url     : https://prove2.me/theorems/7f4fe136-74e3-55c0-a4d6-a3222b207ef2
-- title:
--   T05 helm d even rank (ARR-2026-4FXFTTSA2Q85MSNT)
-- statement:
--   Formalized theorem `HelmGearSNFCore.t05_helm_d_even_rank` from **Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Collapse** (`ARR-2026-4FXFTTSA2Q85MSNT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HelmGearSNFCore.lean` (`ARR-2026-4FXFTTSA2Q85MSNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Coll", AIRR.SCIENCE record ARR-2026-4FXFTTSA2Q85MSNT, https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/ (DOI: 10.5281/zenodo.24967527) — src/lean/HelmGearSNFCore.lean#L36-L37

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem HelmGearSNFCore.t05_helm_d_even_rank (n : Nat) (hn : n ≥ 4) :
    n + (n - 2) + 3 = 2 * n + 1 := by sorry
