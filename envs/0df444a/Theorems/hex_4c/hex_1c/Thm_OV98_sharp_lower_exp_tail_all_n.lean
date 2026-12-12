-- Prove2me | Theorems.hex_4c.hex_1c.Thm_OV98_sharp_lower_exp_tail_all_n
-- name    : OV98.sharp_lower_exp_tail_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:52:29.123703+00:00
-- url     : https://prove2.me/theorems/4c1c8694-ffeb-5473-a97b-96d74db255ac
-- title:
--   Sharp lower exp tail all n: Inductive exponential tail bound for the sharpened lower bound:
-- statement:
--   Inductive exponential tail bound for the sharpened lower bound:
--       16384 * n^6 * 2^n < 5^n for EVERY n >= 34.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.sharp_lower_exp_tail_all_n` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1413-L1469

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.sharp_lower_exp_tail_all_n (n : Nat) (hn : 34 ≤ n) :
    16384 * n ^ 6 * 2 ^ n < 5 ^ n := by sorry
