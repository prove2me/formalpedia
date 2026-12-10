-- Prove2me | Theorems.hex_b8.hex_5c.Thm_ImmanantHermiteWronskian_thm22_nonvertical_column_gap_ge_two
-- name    : ImmanantHermiteWronskian.thm22_nonvertical_column_gap_ge_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:32:29.024111+00:00
-- url     : https://prove2.me/theorems/b85ce9a5-b586-5e3b-8012-fe9a0bb2a005
-- title:
--   Thm22 nonvertical column gap ge two: Whenever a partition has `mu_1 >= 2` (at least 2 positive columns), `Lambda(mu) <= w - 2 < w`
-- statement:
--   Whenever a partition has `mu_1 >= 2` (at least 2 positive columns), `Lambda(mu) <= w - 2 < w`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm22_nonvertical_column_gap_ge_two` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L392-L397

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm22_nonvertical_column_gap_ge_two (c1 c2 : Nat) (rest : List Nat) (hc2 : 1 ≤ c2) :
    altSignedSum (c1 :: c2 :: rest) + 2 ≤ (listSum (c1 :: c2 :: rest) : Int) := by sorry
