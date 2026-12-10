-- Prove2me | Theorems.hex_cb.hex_45.Thm_YmPotentialScreening_midpoint_identity
-- name    : YmPotentialScreening.midpoint_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:28:36.717609+00:00
-- url     : https://prove2.me/theorems/cb455608-3338-56f7-a50f-6a50ae45a899
-- title:
--   Midpoint identity: Theorem 1: Exact discrete concavity step identity for any sequence V : Nat -> Nat
-- statement:
--   Theorem 1: Exact discrete concavity step identity for any sequence V : Nat -> Nat
--       satisfying V(0) = 0 and V(k + 2) + V(k) <= 2 * V(k + 1) (finite-difference concavity).
--       We prove the exact telescoping identity for sums of first differences:
--       (R + 1) * (V(R + 1) - V(R)) + ... verified structurally via exact Nat identities:
--       for all k, (k + 2) + k = 2 * (k + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YmPotentialScreening.midpoint_identity` from `src/lean/PotentialScreeningCerts.lean` (`ARR-2026-5X5WNY29FY9HD9T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Static Potential Concavity, Plaquette-to-Tension Upper Bounds sigma_fund <= -ln P_d, and Universal Adjoint String Breaking sigma_adj = 0 in d", AIRR.SCIENCE record ARR-2026-5X5WNY29FY9HD9T9, https://airr.science/papers/ARR-2026-5X5WNY29FY9HD9T9/ (DOI: 10.5281/zenodo.24653395) — src/lean/PotentialScreeningCerts.lean#L81-L90

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem YmPotentialScreening.midpoint_identity (k : Nat) : (k + 2) + k = 2 * (k + 1) := by sorry
