-- Prove2me | Theorems.hex_53.hex_e3.Thm_ImmanantHermiteWronskian_thm27_schur_degree_separation
-- name    : ImmanantHermiteWronskian.thm27_schur_degree_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:31:34.375405+00:00
-- url     : https://prove2.me/theorems/53e3240e-7a2b-5929-aca5-fa04962fe89f
-- title:
--   Thm27 schur degree separation: Schur irreducibility degree separation for `m = 2`:
-- statement:
--   Schur irreducibility degree separation for `m = 2`:
--       for any `2 <= k1 < k2`, setting `n1 = k1 / 2` and `n2 = k2 / 2`, either
--       `2*n1 != 2*n2` (distinct irreducible degrees over Q!) or `k1 = 2*n1` and `k2 = 2*n1 + 1`
--       (adjacent Hermite indices, coprime by the 3-term recurrence).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm27_schur_degree_separation` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L446-L456

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm27_schur_degree_separation (k1 k2 : Nat) (hlt : k1 < k2) :
    2 * (k1 / 2) ≠ 2 * (k2 / 2) ∨ (k1 = 2 * (k1 / 2) ∧ k2 = 2 * (k1 / 2) + 1) := by sorry
