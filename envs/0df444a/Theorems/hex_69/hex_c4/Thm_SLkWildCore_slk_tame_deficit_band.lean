-- Prove2me | Theorems.hex_69.hex_c4.Thm_SLkWildCore_slk_tame_deficit_band
-- name    : SLkWildCore.slk_tame_deficit_band
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:17:40.00446+00:00
-- url     : https://prove2.me/theorems/69c43dd4-3fdc-52cb-b353-0f5b417fd689
-- title:
--   Slk tame deficit band: Exact tame-deficit inequalities for all k >= 3:
-- statement:
--   Exact tame-deficit inequalities for all k >= 3:
--       1/(2k-2) <= 3/(2k+1) and (2k-2)/(2k+1) > 1/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SLkWildCore.slk_tame_deficit_band` from `src/lean/SLkWildCore.lean` (`ARR-2026-2CENJW9FJX869AMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase", AIRR.SCIENCE record ARR-2026-2CENJW9FJX869AMT, https://airr.science/papers/ARR-2026-2CENJW9FJX869AMT/ (DOI: 10.5281/zenodo.24641738) — src/lean/SLkWildCore.lean#L469-L473

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem SLkWildCore.slk_tame_deficit_band (k : Nat) (hk : k ≥ 3) :
    2 * k + 1 ≤ 3 * (2 * k - 2) ∧ 2 * (2 * k - 2) > 2 * k + 1 := by sorry
