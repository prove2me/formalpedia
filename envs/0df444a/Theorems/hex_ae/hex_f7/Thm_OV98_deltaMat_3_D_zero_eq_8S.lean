-- Prove2me | Theorems.hex_ae.hex_f7.Thm_OV98_deltaMat_3_D_zero_eq_8S
-- name    : OV98.deltaMat_3_D_zero_eq_8S
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:52:52.574519+00:00
-- url     : https://prove2.me/theorems/aef7b126-d16a-555b-a276-a08c37055429
-- title:
--   Delta Mat 3 D zero eq 8 S: Explicit D = 0 equality characterization on the 3x3 boundary:
-- statement:
--   Explicit D = 0 equality characterization on the 3x3 boundary:
--       when D = d1 * d2 * d3 = 0, deltaMat 3 M = 8 * S, which vanishes iff S = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.deltaMat_3_D_zero_eq_8S` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1208-L1219

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.deltaMat_3_D_zero_eq_8S (d1 d2 d3 x y z : Int)
    (hdet : detMat 3 (sym3 d1 d2 d3 x y z) = 0)
    (hD : d1 * d2 * d3 = 0) :
    deltaMat 3 (sym3 d1 d2 d3 x y z) = 8 * (d1 * (z * z) + d2 * (y * y) + d3 * (x * x)) ∧
    (deltaMat 3 (sym3 d1 d2 d3 x y z) = 0 ↔ d1 * (z * z) + d2 * (y * y) + d3 * (x * x) = 0) := by sorry
