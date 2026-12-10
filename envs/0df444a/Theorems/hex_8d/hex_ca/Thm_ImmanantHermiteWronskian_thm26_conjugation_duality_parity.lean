-- Prove2me | Theorems.hex_8d.hex_ca.Thm_ImmanantHermiteWronskian_thm26_conjugation_duality_parity
-- name    : ImmanantHermiteWronskian.thm26_conjugation_duality_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:31:25.080776+00:00
-- url     : https://prove2.me/theorems/8dca6e45-09cc-59d1-ae61-b500dfe98c00
-- title:
--   Thm26 conjugation duality parity: Exact conjugation duality exponent parity: `w - (w - 2k) = 2k`, so multiplying
-- statement:
--   Exact conjugation duality exponent parity: `w - (w - 2k) = 2k`, so multiplying
--       the `u^{w-2k}` coefficient by `(-1)^k` corresponds to `i^{-w} P(i u)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm26_conjugation_duality_parity` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L438-L442

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm26_conjugation_duality_parity (w k : Nat) (hk : 2 * k ≤ w) :
    w - (w - 2 * k) = 2 * k := by sorry
