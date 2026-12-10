-- Prove2me | Theorems.hex_b4.hex_59.Thm_PhoenixPeakSensitivityV2_clock_calendar_aliasing_exact
-- name    : PhoenixPeakSensitivityV2.clock_calendar_aliasing_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:41:36.130899+00:00
-- url     : https://prove2.me/theorems/b4598ed2-04f6-5243-a581-8889d4bedcea
-- title:
--   Clock calendar aliasing exact: Theorem 9 (Exact Signed Clock-Calendar Aliasing Law on `Int`):
-- statement:
--   Theorem 9 (Exact Signed Clock-Calendar Aliasing Law on `Int`):
--       For arbitrary signed calendar peak indices `peak1, peak2 : Int` and signed clock offsets
--       `tau1, tau2 : Int`, whenever `peak1 + tau1 = peak2 + tau2` (equivalently `peak2 - peak1 = tau1 - tau2`),
--       the joined coincident-peak window sum is IDENTICAL, and composing a calendar peak shift `Δ`
--       with an opposite clock shift `-Δ` acts as the exact identity.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.clock_calendar_aliasing_exact` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L265-L279

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.clock_calendar_aliasing_exact (p : Int → Int) (W : Nat) (peak1 tau1 peak2 tau2 : Int)
    (halias : peak1 + tau1 = peak2 + tau2) :
    coincidentWindowSumInt p W peak1 tau1 = coincidentWindowSumInt p W peak2 tau2 ∧
    coincidentWindowSumInt p W (peak1 + (peak2 - peak1)) (tau1 - (peak2 - peak1)) =
      coincidentWindowSumInt p W peak1 tau1 := by sorry
