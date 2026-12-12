-- Prove2me | Theorems.hex_90.hex_23.Thm_OV98_sharp_lower_poly_gt_4n10
-- name    : OV98.sharp_lower_poly_gt_4n10
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:53:04.762356+00:00
-- url     : https://prove2.me/theorems/90231309-5916-5754-92e8-f2f5ff72b405
-- title:
--   Sharp lower poly gt 4n10: Sharpened lower-bound numerator polynomial for L_1(n) - (1/2 + 3/(8n) + 11/(32 n^2) + 1/(4 n^3)):
-- statement:
--   Sharpened lower-bound numerator polynomial for L_1(n) - (1/2 + 3/(8n) + 11/(32 n^2) + 1/(4 n^3)):
--       13 n^10 - 246 n^9 + 1025 n^8 - 1396 n^7 - 60 n^6 + 1680 n^5 - 2208 n^4 + 2276 n^3 - 1048 n^2 + 276 n - 32
--       > 4 n^10 for every n >= 34.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.sharp_lower_poly_gt_4n10` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1354-L1374

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.sharp_lower_poly_gt_4n10 (n : Nat) (hn : 34 ≤ n) :
    4 * (n : Int) ^ 10 <
    13 * (n : Int) ^ 10 - 246 * (n : Int) ^ 9 + 1025 * (n : Int) ^ 8 - 1396 * (n : Int) ^ 7 -
    60 * (n : Int) ^ 6 + 1680 * (n : Int) ^ 5 - 2208 * (n : Int) ^ 4 + 2276 * (n : Int) ^ 3 -
    1048 * (n : Int) ^ 2 + 276 * (n : Int) - 32 := by sorry
