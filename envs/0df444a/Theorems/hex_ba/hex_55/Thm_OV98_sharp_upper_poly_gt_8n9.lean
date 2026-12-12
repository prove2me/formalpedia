-- Prove2me | Theorems.hex_ba.hex_55.Thm_OV98_sharp_upper_poly_gt_8n9
-- name    : OV98.sharp_upper_poly_gt_8n9
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:52:59.275306+00:00
-- url     : https://prove2.me/theorems/ba55eae7-01ee-53b7-8d49-e24c8ca9937f
-- title:
--   Sharp upper poly gt 8n9: Sharpened upper-bound numerator polynomial for (1/2 + 3/(8n) + 11/(32 n^2) + 5/(8 n^3)) - U_2(n):
-- statement:
--   Sharpened upper-bound numerator polynomial for (1/2 + 3/(8n) + 11/(32 n^2) + 5/(8 n^3)) - U_2(n):
--       20 n^9 - 370 n^8 + 1826 n^7 - 4647 n^6 + 7764 n^5 - 8476 n^4 + 5504 n^3 - 2532 n^2 + 676 n - 80
--       > 8 n^9 for every n >= 26.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.sharp_upper_poly_gt_8n9` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1297-L1352

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.sharp_upper_poly_gt_8n9 (n : Nat) (hn : 26 ≤ n) :
    8 * (n : Int) ^ 9 <
    20 * (n : Int) ^ 9 - 370 * (n : Int) ^ 8 + 1826 * (n : Int) ^ 7 - 4647 * (n : Int) ^ 6 +
    7764 * (n : Int) ^ 5 - 8476 * (n : Int) ^ 4 + 5504 * (n : Int) ^ 3 - 2532 * (n : Int) ^ 2 +
    676 * (n : Int) - 80 := by sorry
