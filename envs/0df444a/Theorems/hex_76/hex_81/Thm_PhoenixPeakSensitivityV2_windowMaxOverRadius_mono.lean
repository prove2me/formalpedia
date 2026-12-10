-- Prove2me | Theorems.hex_76.hex_81.Thm_PhoenixPeakSensitivityV2_windowMaxOverRadius_mono
-- name    : PhoenixPeakSensitivityV2.windowMaxOverRadius_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:42:02.068958+00:00
-- url     : https://prove2.me/theorems/76817082-3f18-5e94-9431-f21dc3b1cd64
-- title:
--   Window Max Over Radius mono: Window envelope monotonicity in the actual clock-uncertainty radius `Δ`:
-- statement:
--   Window envelope monotonicity in the actual clock-uncertainty radius `Δ`:
--       `Δ1 <= Δ2` implies `windowMaxOverRadius p t0 W Δ1 <= windowMaxOverRadius p t0 W Δ2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.windowMaxOverRadius_mono` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L392-L400

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.windowMaxOverRadius_mono (p : Nat → Int) (t0 W Δ1 Δ2 : Nat) (hle : Δ1 ≤ Δ2) :
    windowMaxOverRadius p t0 W Δ1 ≤ windowMaxOverRadius p t0 W Δ2 := by sorry
