-- Prove2me | Theorems.hex_61.hex_a9.Thm_OV98_nat_coeff_le_pow
-- name    : OV98.nat_coeff_le_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:51:03.179186+00:00
-- url     : https://prove2.me/theorems/61a9b5b2-ca27-5ae3-8267-d2a69a774ecf
-- title:
--   Nat coeff le pow (ARR-2026-6T113DM5AT86CB15)
-- statement:
--   Formalized theorem `OV98.nat_coeff_le_pow` from **Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and Top-Hook Dominance** (`ARR-2026-6T113DM5AT86CB15`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1291-L1295

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.nat_coeff_le_pow (k c p : Nat) (hk : c ≤ k) :
    c * k ^ p ≤ k ^ (p + 1) := by sorry
