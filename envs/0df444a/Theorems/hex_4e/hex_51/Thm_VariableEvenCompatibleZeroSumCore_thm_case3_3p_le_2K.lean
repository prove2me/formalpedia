-- Prove2me | Theorems.hex_4e.hex_51.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_3p_le_2K
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_3p_le_2K
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:33:20.178176+00:00
-- url     : https://prove2.me/theorems/4e512c6a-dfbc-5cd2-968b-c28fb6004fdd
-- title:
--   Thm case3 3p le 2 K: Number of 2 (mod 4) block pairs satisfies 3p <= 2K (and 3p <= K - 1 whenever 3p <= K and 3 ∤ K)
-- statement:
--   Number of 2 (mod 4) block pairs satisfies 3p <= 2K (and 3p <= K - 1 whenever 3p <= K and 3 ∤ K).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case3_3p_le_2K` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L209-L211

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_3p_le_2K (K p : Nat) (hsum : 12 * p ≤ 8 * K) : 3 * p ≤ 2 * K := by sorry
