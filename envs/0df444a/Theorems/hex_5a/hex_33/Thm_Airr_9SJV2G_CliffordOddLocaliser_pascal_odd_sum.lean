-- Prove2me | Theorems.hex_5a.hex_33.Thm_Airr_9SJV2G_CliffordOddLocaliser_pascal_odd_sum
-- name    : Airr_9SJV2G.CliffordOddLocaliser.pascal_odd_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:35:44.939792+00:00
-- url     : https://prove2.me/theorems/5a33c2a5-624f-50f1-9879-6d60d87f48b2
-- title:
--   Pascal odd sum: Inductive odd-index Pascal sum: `sum_{j=0}^{m} binom(n+1, 2j+1) = sum_{i=0}^{2m+1} binom(n, i)`
-- statement:
--   Inductive odd-index Pascal sum: `sum_{j=0}^{m} binom(n+1, 2j+1) = sum_{i=0}^{2m+1} binom(n, i)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SJV2G.CliffordOddLocaliser.pascal_odd_sum` from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L295-L313

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.pascal_odd_sum (n m : Nat) :
    (List.range (m + 1)).foldl (fun acc j => acc + binom (n + 1) (2 * j + 1)) 0 =
      sumBinom n (2 * m + 1) := by sorry
