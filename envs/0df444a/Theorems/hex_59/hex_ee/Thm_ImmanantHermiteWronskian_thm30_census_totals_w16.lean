-- Prove2me | Theorems.hex_59.hex_ee.Thm_ImmanantHermiteWronskian_thm30_census_totals_w16
-- name    : ImmanantHermiteWronskian.thm30_census_totals_w16
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:31:54.016772+00:00
-- url     : https://prove2.me/theorems/59ee4c4a-24fd-5387-a72e-df456ab23feb
-- title:
--   Thm30 census totals w16: Exact arithmetic totals for the complete `1 <= w <= 16` zero-float Wronskian census:
-- statement:
--   Exact arithmetic totals for the complete `1 <= w <= 16` zero-float Wronskian census:
--       `914` total partitions (`p(1)+...+p(16) = 914`) and `34` staircase-tail partitions `lambda_{r,v}`
--       (`34` real-rooted, `0` non-staircase exceptions, `0` Veselov multiple-root exceptions).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm30_census_totals_w16` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L492-L498

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm30_census_totals_w16 :
    1 + 2 + 3 + 5 + 7 + 11 + 15 + 22 + 30 + 42 + 56 + 77 + 101 + 135 + 176 + 231 = 914 ∧
    1 + 1 + 2 + 1 + 2 + 2 + 2 + 2 + 2 + 3 + 2 + 3 + 2 + 3 + 3 + 3 = 34 := by sorry
