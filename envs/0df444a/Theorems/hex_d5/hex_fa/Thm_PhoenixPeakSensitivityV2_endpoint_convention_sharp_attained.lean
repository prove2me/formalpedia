-- Prove2me | Theorems.hex_d5.hex_fa.Thm_PhoenixPeakSensitivityV2_endpoint_convention_sharp_attained
-- name    : PhoenixPeakSensitivityV2.endpoint_convention_sharp_attained
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:42:49.373262+00:00
-- url     : https://prove2.me/theorems/d5fab925-34e9-5490-96fd-cf1d219e7028
-- title:
--   Endpoint convention sharp attained: Theorem 3b (Strict Sharpness / Attainment of Endpoint Bound):
-- statement:
--   Theorem 3b (Strict Sharpness / Attainment of Endpoint Bound):
--       For EVERY `lo <= hi`, `t`, and `W >= 1`, there exists a trace `p` bounded in `[lo, hi]`
--       achieving exact equality `|windowSum p (t + 1) W - windowSum p t W| = hi - lo`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.endpoint_convention_sharp_attained` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L127-L139

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.endpoint_convention_sharp_attained (lo hi : Int) (hle : lo ≤ hi) (t W : Nat) (hW : 1 ≤ W) :
    ∃ p : Nat → Int, (∀ i, lo ≤ p i ∧ p i ≤ hi) ∧
      iabs (windowSum p (t + 1) W - windowSum p t W) = hi - lo := by sorry
