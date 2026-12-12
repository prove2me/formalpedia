-- Prove2me | Theorems.hex_80.hex_15.Thm_OV98_int_pow_step
-- name    : OV98.int_pow_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:50:55.16936+00:00
-- url     : https://prove2.me/theorems/8015d32d-ac32-5600-957c-f5378b17f1df
-- title:
--   Int pow step (ARR-2026-6T113DM5AT86CB15)
-- statement:
--   Formalized theorem `OV98.int_pow_step` from **Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and Top-Hook Dominance** (`ARR-2026-6T113DM5AT86CB15`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1282-L1283

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.int_pow_step (n : Int) (k : Nat) : n ^ (k + 1) = n * n ^ k := by sorry
