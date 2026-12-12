-- Prove2me | Theorems.hex_80.hex_6c.Thm_Airr_9SJV2G_CliffordOddLocaliser_binom_gt
-- name    : Airr_9SJV2G.CliffordOddLocaliser.binom_gt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:35:33.796557+00:00
-- url     : https://prove2.me/theorems/806c7dbc-96b6-5f62-8ea5-e762dfd6bd73
-- title:
--   Binom gt (ARR-2026-0T8VR98ND49SJV2G)
-- statement:
--   Formalized theorem `Airr_9SJV2G.CliffordOddLocaliser.binom_gt` from **Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers** (`ARR-2026-0T8VR98ND49SJV2G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L232-L242

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.binom_gt (n k : Nat) (h : k > n) : binom n k = 0 := by sorry
