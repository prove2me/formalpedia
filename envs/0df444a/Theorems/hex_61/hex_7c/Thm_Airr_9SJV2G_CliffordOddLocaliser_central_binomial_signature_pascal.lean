-- Prove2me | Theorems.hex_61.hex_7c.Thm_Airr_9SJV2G_CliffordOddLocaliser_central_binomial_signature_pascal
-- name    : Airr_9SJV2G.CliffordOddLocaliser.central_binomial_signature_pascal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:35:51.4043+00:00
-- url     : https://prove2.me/theorems/617ce862-8747-514e-a471-a981e538dc29
-- title:
--   Central binomial signature pascal: Exact all-`r` Pascal cancellation: `sumBinom (2*r) r = sumBinom (2*r) (r - 1) + binom (2*r) r`
-- statement:
--   Exact all-`r` Pascal cancellation: `sumBinom (2*r) r = sumBinom (2*r) (r - 1) + binom (2*r) r`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SJV2G.CliffordOddLocaliser.central_binomial_signature_pascal` from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L335-L341

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.central_binomial_signature_pascal (r : Nat) (hr : r ≥ 1) :
    sumBinom (2 * r) r = sumBinom (2 * r) (r - 1) + binom (2 * r) r := by sorry
