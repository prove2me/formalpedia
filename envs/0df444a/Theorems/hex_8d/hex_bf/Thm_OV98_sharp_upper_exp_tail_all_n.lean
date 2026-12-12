-- Prove2me | Theorems.hex_8d.hex_bf.Thm_OV98_sharp_upper_exp_tail_all_n
-- name    : OV98.sharp_upper_exp_tail_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:52:22.629383+00:00
-- url     : https://prove2.me/theorems/8dbf3158-3d3a-5780-a7d4-419d97aefc91
-- title:
--   Sharp upper exp tail all n: Inductive exponential tail bound for the sharpened upper bound:
-- statement:
--   Inductive exponential tail bound for the sharpened upper bound:
--       16 * n^3 * 2^n < 5^n for EVERY n >= 11.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.sharp_upper_exp_tail_all_n` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1376-L1411

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.sharp_upper_exp_tail_all_n (n : Nat) (hn : 11 ≤ n) :
    16 * n ^ 3 * 2 ^ n < 5 ^ n := by sorry
