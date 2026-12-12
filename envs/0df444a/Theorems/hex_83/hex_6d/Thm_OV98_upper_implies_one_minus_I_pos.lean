-- Prove2me | Theorems.hex_83.hex_6d.Thm_OV98_upper_implies_one_minus_I_pos
-- name    : OV98.upper_implies_one_minus_I_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:51:53.338948+00:00
-- url     : https://prove2.me/theorems/836d292a-e811-59e1-8504-9212963e942a
-- title:
--   Upper implies one minus I pos: Self-contained positivity of 1 - I_{n-2}(n) from (n-1)*I_{n-2}(n) <= n/2 - 1/8 < n - 1 for n >= 3
-- statement:
--   Self-contained positivity of 1 - I_{n-2}(n) from (n-1)*I_{n-2}(n) <= n/2 - 1/8 < n - 1 for n >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV98.upper_implies_one_minus_I_pos` from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1609-L1612

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.upper_implies_one_minus_I_pos (n : Nat) (hn : 3 ≤ n) :
    (4 * (n : Int) - 1) < 8 * ((n : Int) - 1) := by sorry
