-- Prove2me | Theorems.hex_c3.hex_78.Thm_ImmanantHermiteWronskian_thm21_alternating_column_gap_exact
-- name    : ImmanantHermiteWronskian.thm21_alternating_column_gap_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:31:01.287937+00:00
-- url     : https://prove2.me/theorems/c3787054-0585-5998-b8a9-1b1c12af092f
-- title:
--   Thm21 alternating column gap exact (ARR-2026-0XJ6EWWNAA8279GG)
-- statement:
--   Formalized theorem `ImmanantHermiteWronskian.thm21_alternating_column_gap_exact` from **Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials** (`ARR-2026-0XJ6EWWNAA8279GG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L379-L390

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm21_alternating_column_gap_exact (cols : List Nat) :
    (listSum cols : Int) - altSignedSum cols = 2 * (evenPosSum cols : Int) := by sorry
