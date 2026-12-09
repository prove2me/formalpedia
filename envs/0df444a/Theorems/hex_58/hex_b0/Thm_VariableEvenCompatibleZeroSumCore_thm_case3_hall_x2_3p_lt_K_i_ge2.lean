-- Prove2me | Theorems.hex_58.hex_b0.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_hall_x2_3p_lt_K_i_ge2
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_lt_K_i_ge2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:34:07.907778+00:00
-- url     : https://prove2.me/theorems/58b02dbb-8550-50be-b89c-e7f6e7708257
-- title:
--   Thm case3 hall x2 3p lt K i ge2 (ARR-2026-54S4DN3GFX947RB8)
-- statement:
--   Formalized theorem `VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_lt_K_i_ge2` from **Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups** (`ARR-2026-54S4DN3GFX947RB8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L281-L287

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_lt_K_i_ge2 (K p d1 di d_partner sum_other : Nat)
    (hp : 2 ≤ p) (h3p : 3 * p ≤ K - 1)
    (hord1 : di ≤ d1) (hord2 : d_partner ≤ di)
    (hd1_in : d1 ≤ sum_other)
    (htot : di + d_partner + sum_other = 2 * K - 3 * p) :
    3 ≤ sum_other := by sorry
