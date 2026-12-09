-- Prove2me | Theorems.hex_9d.hex_3d.Thm_VariableEvenCompatibleZeroSumCore_thm_case2_L_le_U
-- name    : VariableEvenCompatibleZeroSumCore.thm_case2_L_le_U
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:32:33.628119+00:00
-- url     : https://prove2.me/theorems/9d3d69f0-6c9c-5ad1-b012-52410283131b
-- title:
--   Thm case2 L le U (ARR-2026-54S4DN3GFX947RB8)
-- statement:
--   Formalized theorem `VariableEvenCompatibleZeroSumCore.thm_case2_L_le_U` from **Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups** (`ARR-2026-54S4DN3GFX947RB8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L157-L163

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case2_L_le_U (K M r : Nat)
    (hM : 2 ≤ M) (hr_lo : 4 ≤ r) (hr_hi : r ≤ 4 * K + 2 * M) (hr_even : r % 2 = 0) :
    case2Lower M r ≤ case2Upper K r := by sorry
