-- Prove2me | Theorems.hex_66.hex_e1.Thm_Airr_9SJV2G_CliffordOddLocaliser_binom_self
-- name    : Airr_9SJV2G.CliffordOddLocaliser.binom_self
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:36:27.327638+00:00
-- url     : https://prove2.me/theorems/66e1bcc5-e2bc-5f09-9e99-11639247c0ff
-- title:
--   Binom self (ARR-2026-0T8VR98ND49SJV2G)
-- statement:
--   Formalized theorem `Airr_9SJV2G.CliffordOddLocaliser.binom_self` from **Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers** (`ARR-2026-0T8VR98ND49SJV2G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L244-L248

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.binom_self (n : Nat) : binom n n = 1 := by sorry
