-- Prove2me | Theorems.hex_8e.hex_01.Thm_ImmanantHermiteWronskian_thm07_monodromy_forces_c1_zero
-- name    : ImmanantHermiteWronskian.thm07_monodromy_forces_c1_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:29:37.098094+00:00
-- url     : https://prove2.me/theorems/8e0171d4-9fd5-53f2-875d-03f6c6fedabf
-- title:
--   Thm07 monodromy forces c1 zero: Trivial monodromy forces `c1 = 0`: if `R * c1 = 0` with `R > 0`, then `c1 = 0`
-- statement:
--   Trivial monodromy forces `c1 = 0`: if `R * c1 = 0` with `R > 0`, then `c1 = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm07_monodromy_forces_c1_zero` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L121-L127

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm07_monodromy_forces_c1_zero (R : Nat) (c1 : Int) (hR : 0 < R)
    (heq : (R : Int) * c1 = 0) : c1 = 0 := by sorry
