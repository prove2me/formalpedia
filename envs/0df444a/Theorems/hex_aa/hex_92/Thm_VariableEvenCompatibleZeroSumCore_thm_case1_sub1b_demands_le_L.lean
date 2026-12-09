-- Prove2me | Theorems.hex_aa.hex_92.Thm_VariableEvenCompatibleZeroSumCore_thm_case1_sub1b_demands_le_L
-- name    : VariableEvenCompatibleZeroSumCore.thm_case1_sub1b_demands_le_L
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:32:19.156815+00:00
-- url     : https://prove2.me/theorems/aa92e997-1ace-529e-9148-96cfa4843fae
-- title:
--   Thm case1 sub1b demands le L: Case 1 Subcase 1b: For sorted r1 >= r2 >= r3 >= r4 >= 4 with r1 >= 6, r1 <= 2M,
-- statement:
--   Case 1 Subcase 1b: For sorted r1 >= r2 >= r3 >= r4 >= 4 with r1 >= 6, r1 <= 2M,
--   and r1 + r2 + r3 + r4 <= 4M + 4, every cyclic pair-packing demand satisfies d_j' <= M - 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case1_sub1b_demands_le_L` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L131-L140

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case1_sub1b_demands_le_L (M r1 r2 r3 r4 : Nat)
    (hM : 2 ≤ M) (hr1_lo : 6 ≤ r1) (hr1_hi : r1 ≤ 2 * M)
    (hord12 : r2 ≤ r1) (hord23 : r3 ≤ r2) (hord34 : r4 ≤ r3)
    (hr4_even : r4 % 2 = 0)
    (hsum4 : r1 + r2 + r3 + r4 ≤ 4 * M + 4) :
    (r1 - 4) / 2 ≤ M - 2 ∧ (r2 - 4) / 2 ≤ M - 2 ∧
    (r3 - 4) / 2 ≤ M - 2 ∧ r4 / 2 ≤ M - 2 := by sorry
