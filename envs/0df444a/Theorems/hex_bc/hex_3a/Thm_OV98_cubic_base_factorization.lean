-- Prove2me | Theorems.hex_bc.hex_3a.Thm_OV98_cubic_base_factorization
-- name    : OV98.cubic_base_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:50:45.243982+00:00
-- url     : https://prove2.me/theorems/bc3ab8f1-caf5-59b7-8652-23c6f550613f
-- title:
--   Cubic base factorization: Cubic AM-GM algebraic core for the n = 3 base case:
-- statement:
--   Cubic AM-GM algebraic core for the n = 3 base case:
--       2 a^3 + 3 a^2 d - d^3 = (a + d)^2 * (2 a - d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.cubic_base_factorization` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1232-L1256

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.cubic_base_factorization (a d : Int) :
    2 * a ^ 3 + 3 * a ^ 2 * d - d ^ 3 = (a + d) ^ 2 * (2 * a - d) := by sorry
