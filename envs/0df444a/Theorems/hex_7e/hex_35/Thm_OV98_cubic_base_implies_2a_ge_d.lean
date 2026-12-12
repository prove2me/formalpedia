-- Prove2me | Theorems.hex_7e.hex_35.Thm_OV98_cubic_base_implies_2a_ge_d
-- name    : OV98.cubic_base_implies_2a_ge_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:52:11.136281+00:00
-- url     : https://prove2.me/theorems/7e35d83a-9da8-5075-80fd-4b56bf0f5324
-- title:
--   Cubic base implies 2a ge d (ARR-2026-6T113DM5AT86CB15)
-- statement:
--   Formalized theorem `OV98.cubic_base_implies_2a_ge_d` from **Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and Top-Hook Dominance** (`ARR-2026-6T113DM5AT86CB15`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` (`ARR-2026-6T113DM5AT86CB15`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean#L1258-L1272

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem OV98.cubic_base_implies_2a_ge_d (a d : Int) (ha : 0 ≤ a) (hd : 0 < d)
    (hge : 0 ≤ 2 * a ^ 3 + 3 * a ^ 2 * d - d ^ 3) :
    d ≤ 2 * a := by sorry
