-- Prove2me | Theorems.hex_8d.hex_1e.Thm_VariableEvenCompatibleZeroSumCore_thm_case2_good_orbits_in_2Q
-- name    : VariableEvenCompatibleZeroSumCore.thm_case2_good_orbits_in_2Q
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:33:10.948216+00:00
-- url     : https://prove2.me/theorems/8d1ed00c-9936-59ad-98dc-77b6e304ce11
-- title:
--   Thm case2 good orbits in 2 Q (ARR-2026-54S4DN3GFX947RB8)
-- statement:
--   Formalized theorem `VariableEvenCompatibleZeroSumCore.thm_case2_good_orbits_in_2Q` from **Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups** (`ARR-2026-54S4DN3GFX947RB8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L200-L205

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case2_good_orbits_in_2Q (K M : Nat)
    (hK : 1 ≤ K) (hM : 8 * K * K - 2 * K ≤ M) :
    K + 1 ≤ (M - 2 * K) / 2 := by sorry
