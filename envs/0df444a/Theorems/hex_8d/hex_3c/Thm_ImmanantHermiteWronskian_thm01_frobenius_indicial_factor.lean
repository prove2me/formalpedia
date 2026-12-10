-- Prove2me | Theorems.hex_8d.hex_3c.Thm_ImmanantHermiteWronskian_thm01_frobenius_indicial_factor
-- name    : ImmanantHermiteWronskian.thm01_frobenius_indicial_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:29:15.760485+00:00
-- url     : https://prove2.me/theorems/8d3c766e-52ad-569c-b53e-7394a1a41e1e
-- title:
--   Thm01 frobenius indicial factor: Exact Frobenius indicial difference: `(n - d)(n - d - 1) - d(d + 1) = n(n - 2d - 1)`
-- statement:
--   Exact Frobenius indicial difference: `(n - d)(n - d - 1) - d(d + 1) = n(n - 2d - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm01_frobenius_indicial_factor` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L16-L34

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm01_frobenius_indicial_factor (n d : Int) :
    (n - d) * (n - d - 1) - d * (d + 1) = n * (n - 2 * d - 1) := by sorry
