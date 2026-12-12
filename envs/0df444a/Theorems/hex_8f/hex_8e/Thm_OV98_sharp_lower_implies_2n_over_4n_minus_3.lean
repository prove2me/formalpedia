-- Prove2me | Theorems.hex_8f.hex_8e.Thm_OV98_sharp_lower_implies_2n_over_4n_minus_3
-- name    : OV98.sharp_lower_implies_2n_over_4n_minus_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:52:40.796293+00:00
-- url     : https://prove2.me/theorems/8f8ed057-3110-53a9-bb4e-f81897b28223
-- title:
--   Sharp lower implies 2n over 4n minus 3: The sharpened lower bound 1/2 + 3/(8n) + 11/(32 n^2) + 1/(4 n^3) strictly exceeds
-- statement:
--   The sharpened lower bound 1/2 + 3/(8n) + 11/(32 n^2) + 1/(4 n^3) strictly exceeds
--       the Y_3 + I_{n-3} separation threshold 2n/(4n - 3) for every n >= 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.sharp_lower_implies_2n_over_4n_minus_3` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1550-L1574

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.sharp_lower_implies_2n_over_4n_minus_3 (n : Nat) (hn : 4 ≤ n) :
    64 * (n : Int) ^ 4 < (4 * (n : Int) - 3) * (16 * (n : Int) ^ 3 + 12 * (n : Int) ^ 2 + 11 * (n : Int) + 8) := by sorry
