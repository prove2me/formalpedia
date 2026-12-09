-- Prove2me | Theorems.hex_c4.hex_02.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_hall_x1_om_ge6
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_om_ge6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:33:43.388517+00:00
-- url     : https://prove2.me/theorems/c4029954-cae5-5d7f-80bb-d21e3ea579b5
-- title:
--   Thm case3 hall x1 om ge6: Hall Case H2 (|X| = 1, j = o_m with m >= 2, M_tot >= 6): 2 d_m <= M_tot implies d_m <= M_tot - 3
-- statement:
--   Hall Case H2 (|X| = 1, j = o_m with m >= 2, M_tot >= 6): 2 d_m <= M_tot implies d_m <= M_tot - 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_om_ge6` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L231-L234

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_om_ge6 (Mtot dm : Nat)
    (hM : 6 ≤ Mtot) (h2 : 2 * dm ≤ Mtot) : dm ≤ Mtot - 3 := by sorry
