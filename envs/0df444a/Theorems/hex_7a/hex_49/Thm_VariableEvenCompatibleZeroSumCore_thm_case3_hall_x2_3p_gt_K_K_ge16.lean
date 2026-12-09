-- Prove2me | Theorems.hex_7a.hex_49.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_hall_x2_3p_gt_K_K_ge16
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_K_ge16
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:34:30.883949+00:00
-- url     : https://prove2.me/theorems/7a49347b-a086-581f-86ff-9acc1fa1e89f
-- title:
--   Thm case3 hall x2 3p gt K K ge16 (ARR-2026-54S4DN3GFX947RB8)
-- statement:
--   Formalized theorem `VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_K_ge16` from **Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups** (`ARR-2026-54S4DN3GFX947RB8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L305-L315

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_gt_K_K_ge16 (K Mtot i di d_partner sum_other : Nat)
    (hK : 16 ≤ K) (hM : Mtot ≤ 6) (hi : 2 ≤ i) (hd_pos : 1 ≤ d_partner)
    (hord : d_partner ≤ di)
    (hother_i4 : 4 ≤ i → 3 * di ≤ sum_other) :
    (i ≤ 3 ∧ 3 * i ≤ K - Mtot) ∨ (4 ≤ i ∧ 3 ≤ sum_other) := by sorry
