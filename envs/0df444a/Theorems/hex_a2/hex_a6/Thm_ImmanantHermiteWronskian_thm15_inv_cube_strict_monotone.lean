-- Prove2me | Theorems.hex_a2.hex_a6.Thm_ImmanantHermiteWronskian_thm15_inv_cube_strict_monotone
-- name    : ImmanantHermiteWronskian.thm15_inv_cube_strict_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:30:32.272624+00:00
-- url     : https://prove2.me/theorems/a2a6bdec-5dbf-5124-a04a-fb03aedced80
-- title:
--   Thm15 inv cube strict monotone: Exact 1D convexity algebra for `f(t) = 2/t^2`: for any `t1 != t2` with `t1 > 0, t2 > 0`,
-- statement:
--   Exact 1D convexity algebra for `f(t) = 2/t^2`: for any `t1 != t2` with `t1 > 0, t2 > 0`,
--       `(t1 - t2) * (t2^3 - t1^3) < 0`, i.e., `g(t) = -4/t^3` is strictly increasing on `(0, inf)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm15_inv_cube_strict_monotone` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L251-L263

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm15_inv_cube_strict_monotone (t1 t2 : Int) (h1 : 0 < t1) (h2 : 0 < t2) (hlt : t1 < t2) :
    t1 * t1 * t1 < t2 * t2 * t2 := by sorry
