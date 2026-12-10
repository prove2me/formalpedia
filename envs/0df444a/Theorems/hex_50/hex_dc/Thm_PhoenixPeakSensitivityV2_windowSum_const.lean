-- Prove2me | Theorems.hex_50.hex_dc.Thm_PhoenixPeakSensitivityV2_windowSum_const
-- name    : PhoenixPeakSensitivityV2.windowSum_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:41:13.518264+00:00
-- url     : https://prove2.me/theorems/50dc1ece-2205-56f8-90c4-6bfef74f3998
-- title:
--   Window Sum const: Helper: constant trace window sum equals `W * c`
-- statement:
--   Helper: constant trace window sum equals `W * c`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.windowSum_const` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L72-L85

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.windowSum_const (p : Nat → Int) (t W : Nat) (c : Int)
    (hc : ∀ i, t ≤ i → i < t + W → p i = c) :
    windowSum p t W = (W : Int) * c := by sorry
