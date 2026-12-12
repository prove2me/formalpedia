-- Prove2me | Theorems.hex_54.hex_1a.Thm_Airr_9SJV2G_CliffordOddLocaliser_odd_localiser_staircase_chain
-- name    : Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_staircase_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:34:57.610048+00:00
-- url     : https://prove2.me/theorems/541aeff6-8c1d-5951-ba6f-9b8111c844ce
-- title:
--   Odd localiser staircase chain: Cleared-denominator geometric staircase negativity inequalities for every odd `n = 2k+1`:
-- statement:
--   Cleared-denominator geometric staircase negativity inequalities for every odd `n = 2k+1`:
--       with 1-indexed `a_j = 4^(j-1)` (`p := 4^(j-1) > 0`), `b_j = 1 / (2 * 4^(j-1))`, and `b_0 = 2`,
--       proves `a_j < 1/b_j` (`p < 2*p`), `1/a_{j+1} < b_j` (`1 < 2` via `2*p < 4*p`), and `1/a_1 < b_0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_staircase_chain` from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L136-L143

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_staircase_chain (m : Nat) :
    let p : Nat := 4 ^ m
    p > 0 ∧ p < 2 * p ∧ 2 * p < 4 * p ∧ (1 : Nat) < 2 := by sorry
