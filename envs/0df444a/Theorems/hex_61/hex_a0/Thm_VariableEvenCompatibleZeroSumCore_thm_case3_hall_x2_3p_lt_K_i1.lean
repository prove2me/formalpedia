-- Prove2me | Theorems.hex_61.hex_a0.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_hall_x2_3p_lt_K_i1
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_lt_K_i1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:34:01.734436+00:00
-- url     : https://prove2.me/theorems/61a03b91-330a-56e9-8202-eb6e8b467fd4
-- title:
--   Thm case3 hall x2 3p lt K i1: Hall Case H3 (|X| = 2, p >= 2, 3p <= K - 1):
-- statement:
--   Hall Case H3 (|X| = 2, p >= 2, 3p <= K - 1):
--     (a) For i = 1 (pair (o_1, o_{2p})), d(o_1) + d(o_{2p}) <= (2K - 3p) - 3;
--     (b) For i >= 2 (pair (o_i, o_{2p+1-i})), d(o_i) + d(o_{2p+1-i}) <= (2K - 3p) - 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_lt_K_i1` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L270-L279

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_hall_x2_3p_lt_K_i1 (K p d1 d2p sum_other : Nat)
    (hp : 2 ≤ p) (h3p : 3 * p ≤ K - 1) (hd1 : d1 ≤ K - 3)
    (htot : d1 + d2p + sum_other = 2 * K - 3 * p)
    (hother : (2 * p - 2) * d2p ≤ sum_other) :
    3 ≤ sum_other := by sorry
