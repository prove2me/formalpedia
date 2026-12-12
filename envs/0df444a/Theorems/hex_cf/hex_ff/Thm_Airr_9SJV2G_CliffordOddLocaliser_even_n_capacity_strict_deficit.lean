-- Prove2me | Theorems.hex_cf.hex_ff.Thm_Airr_9SJV2G_CliffordOddLocaliser_even_n_capacity_strict_deficit
-- name    : Airr_9SJV2G.CliffordOddLocaliser.even_n_capacity_strict_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:34:51.808353+00:00
-- url     : https://prove2.me/theorems/cfffd83c-2d2c-5567-ab0e-0cd9b730bc45
-- title:
--   Even n capacity strict deficit: Strict unitarity deficit `2*floor((2k-1)/2) < 2*floor(2k/2)` at every even dimension `n = 2k >= 2`
-- statement:
--   Strict unitarity deficit `2*floor((2k-1)/2) < 2*floor(2k/2)` at every even dimension `n = 2k >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SJV2G.CliffordOddLocaliser.even_n_capacity_strict_deficit` from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L131-L134

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.even_n_capacity_strict_deficit (k : Nat) (hk : k ≥ 1) :
    2 * ((2 * k - 1) / 2) < 2 * ((2 * k) / 2) := by sorry
