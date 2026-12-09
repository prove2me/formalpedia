-- Prove2me | Theorems.hex_77.hex_90.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_hall_x1_small_Mtot_K_ge16
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_small_Mtot_K_ge16
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:33:50.215251+00:00
-- url     : https://prove2.me/theorems/779099cd-1a4d-5b95-b533-0921b345a7d2
-- title:
--   Thm case3 hall x1 small Mtot K ge16: Hall Case H2 (|X| = 1, M_tot <= 5, K >= 16): Z = {0..K-M_tot-1} has size >= 11,
-- statement:
--   Hall Case H2 (|X| = 1, M_tot <= 5, K >= 16): Z = {0..K-M_tot-1} has size >= 11,
--   covering T_1..T_3 completely (0 ones) and leaving <= 1 one in T_4 when M_tot = 5,
--   and for m >= 5, 5 d_m <= 5 implies d_m <= 1 <= M_tot - 3 when M_tot = 5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_small_Mtot_K_ge16` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L236-L262

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_small_Mtot_K_ge16 (K Mtot m dm : Nat)
    (hK : 16 ≤ K) (hM_le : Mtot ≤ 5) (hm : 2 ≤ m)
    (hsum : m * dm ≤ Mtot) :
    (m ≤ 3 ∧ 3 * m ≤ K - Mtot) ∨
    (m = 4 ∧ dm ≤ Mtot - (3 * 4 - (K - Mtot))) ∨
    (5 ≤ m ∧ dm ≤ Mtot - 3) ∨
    dm = 0 := by sorry
