-- Prove2me | Theorems.hex_bb.hex_9c.Thm_ImmanantHermiteWronskian_thm17_staircase_C1_zero
-- name    : ImmanantHermiteWronskian.thm17_staircase_C1_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:32:23.492989+00:00
-- url     : https://prove2.me/theorems/bb9c42a1-71e8-53b8-9f17-fb7eb4e5c3ee
-- title:
--   Thm17 staircase C1 zero: Every staircase `delta_r` is self-conjugate, hence has `C_1(delta_r) = 0` for all `r >= 0`
-- statement:
--   Every staircase `delta_r` is self-conjugate, hence has `C_1(delta_r) = 0` for all `r >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm17_staircase_C1_zero` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L308-L322

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm17_staircase_C1_zero (r : Nat) :
    twoStaircaseC1.twoStaircaseC1_shifted 0 r = 0 := by sorry
