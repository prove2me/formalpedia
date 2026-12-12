-- Prove2me | Theorems.hex_5e.hex_ae.Thm_OV98_int_coeff_le_pow
-- name    : OV98.int_coeff_le_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:52:16.661561+00:00
-- url     : https://prove2.me/theorems/5eae98ca-eb13-57eb-b340-80d3a5870099
-- title:
--   Int coeff le pow (ARR-2026-6T113DM5AT86CB15)
-- statement:
--   Formalized theorem `OV98.int_coeff_le_pow` from **Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and Top-Hook Dominance** (`ARR-2026-6T113DM5AT86CB15`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1285-L1289

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.int_coeff_le_pow (n : Int) (a b : Int) (k : Nat)
    (hn : 0 ≤ n) (h : a ≤ b * n) :
    a * n ^ k ≤ b * n ^ (k + 1) := by sorry
