-- Prove2me | Theorems.hex_b7.hex_64.Thm_ImmanantHermiteWronskian_thm08_triangular_multiplicity_bounds
-- name    : ImmanantHermiteWronskian.thm08_triangular_multiplicity_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:29:48.70605+00:00
-- url     : https://prove2.me/theorems/b764a40e-ec9e-550b-8d53-3397cbcce162
-- title:
--   Thm08 triangular multiplicity bounds: Triangular pole multiplicity `m(d) = d(d+1)/2` is positive for `d >= 1` and `>= 3` for `d >= 2`
-- statement:
--   Triangular pole multiplicity `m(d) = d(d+1)/2` is positive for `d >= 1` and `>= 3` for `d >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm08_triangular_multiplicity_bounds` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L129-L141

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm08_triangular_multiplicity_bounds (d : Nat) (hd : 1 ≤ d) :
    1 ≤ d * (d + 1) / 2 ∧ (2 ≤ d → 3 ≤ d * (d + 1) / 2) := by sorry
