-- Prove2me | Theorems.hex_d1.hex_6f.Thm_PhoenixPeakSensitivityV2_window_envelope_attained
-- name    : PhoenixPeakSensitivityV2.window_envelope_attained
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:41:55.990452+00:00
-- url     : https://prove2.me/theorems/d16fd130-286b-536b-8966-55b90670f2f3
-- title:
--   Window envelope attained: Both the maximum and minimum of `windowSum` over `[t0 - Δ, t0 + Δ]` are attained at actual
-- statement:
--   Both the maximum and minimum of `windowSum` over `[t0 - Δ, t0 + Δ]` are attained at actual
--       discrete indices in `[t0 - Δ, t0 + Δ]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.window_envelope_attained` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L364-L390

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.window_envelope_attained (p : Nat → Int) (t0 W Δ : Nat) :
    (∃ idxMax : Nat, t0 - Δ ≤ idxMax ∧ idxMax ≤ t0 + Δ ∧
        windowSum p idxMax W = windowMaxOverRadius p t0 W Δ) ∧
    (∃ idxMin : Nat, t0 - Δ ≤ idxMin ∧ idxMin ≤ t0 + Δ ∧
        windowSum p idxMin W = windowMinOverRadius p t0 W Δ) := by sorry
