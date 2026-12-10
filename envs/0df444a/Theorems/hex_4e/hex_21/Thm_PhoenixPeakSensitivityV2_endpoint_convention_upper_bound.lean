-- Prove2me | Theorems.hex_4e.hex_21.Thm_PhoenixPeakSensitivityV2_endpoint_convention_upper_bound
-- name    : PhoenixPeakSensitivityV2.endpoint_convention_upper_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:42:43.717262+00:00
-- url     : https://prove2.me/theorems/4e216049-1d00-55aa-b1f7-72f70b9f087a
-- title:
--   Endpoint convention upper bound: Theorem 3a (Endpoint-Convention Upper Bound):
-- statement:
--   Theorem 3a (Endpoint-Convention Upper Bound):
--       If `lo <= p i <= hi` for all `i`, then `|windowSum p (t + 1) W - windowSum p t W| <= hi - lo`.
--       Dividing by `W >= 1` yields `|mean_end - mean_start| <= (hi - lo) / W`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.endpoint_convention_upper_bound` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L115-L125

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.endpoint_convention_upper_bound (p : Nat → Int) (lo hi : Int)
    (hbd : ∀ i, lo ≤ p i ∧ p i ≤ hi) (t W : Nat) :
    iabs (windowSum p (t + 1) W - windowSum p t W) ≤ hi - lo := by sorry
