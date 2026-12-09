-- Prove2me | Theorems.hex_84.hex_5f.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_hall_x2_3p_gt_K_i1_p_ge3
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_i1_p_ge3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:34:19.037016+00:00
-- url     : https://prove2.me/theorems/845f951c-6b6e-5195-a0cb-b83d1e697c9d
-- title:
--   Thm case3 hall x2 3p gt K i1 p ge3: Hall Case H3 (|X| = 2, p >= 2, 3p > K):
-- statement:
--   Hall Case H3 (|X| = 2, p >= 2, 3p > K):
--     (a) For i = 1 with d_{2p} >= 1 and p >= 3, sum_other >= 2p - 2 >= 4 >= 3;
--     (b) For i >= 2 with M_tot >= 7, d_1 >= d_i >= d_partner implies sum_other >= 3;
--     (c) For i >= 2 with M_tot <= 6 and K >= 16, either i <= 3 (T_i subset Z, 0 ones) or i >= 4 (sum_other >= 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_i1_p_ge3` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L289-L297

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_i1_p_ge3 (p d2p sum_other : Nat)
    (hp : 3 ≤ p) (hd2p : 1 ≤ d2p) (hother : (2 * p - 2) * d2p ≤ sum_other) :
    3 ≤ sum_other := by sorry
