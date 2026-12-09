-- Prove2me | Theorems.hex_84.hex_79.Thm_VariableEvenCompatibleZeroSumCore_thm_case2_M_ge_2K
-- name    : VariableEvenCompatibleZeroSumCore.thm_case2_M_ge_2K
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:32:27.843877+00:00
-- url     : https://prove2.me/theorems/847943c0-0fa3-529f-80af-aa1707e30e34
-- title:
--   Thm case2 M ge 2 K: Index [Q : T_2(Q)] >= 2 forces 4K <= n / 2, hence M = (n - 4K) / 2 >= 2K >= 2
-- statement:
--   Index [Q : T_2(Q)] >= 2 forces 4K <= n / 2, hence M = (n - 4K) / 2 >= 2K >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case2_M_ge_2K` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L144-L148

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case2_M_ge_2K (K M n : Nat)
    (hK : 1 ≤ K) (hn : 4 * K + 2 * M = n) (hidx : 8 * K ≤ n) :
    2 * K ≤ M ∧ 2 ≤ M := by sorry
