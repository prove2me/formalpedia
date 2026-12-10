-- Prove2me | Theorems.hex_5a.hex_76.Thm_PhoenixPeakSensitivityV2_k_shift_span_upper_bound
-- name    : PhoenixPeakSensitivityV2.k_shift_span_upper_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:43:41.87886+00:00
-- url     : https://prove2.me/theorems/5a7616f7-7fe9-52df-b42d-b3f93c52b409
-- title:
--   K shift span upper bound: Theorem 4a (Bounded `k`-Step Shift Upper Bound):
-- statement:
--   Theorem 4a (Bounded `k`-Step Shift Upper Bound):
--       If `lo <= p i <= hi` for all `i`, then for EVERY shift `k >= 0`:
--       `|windowSum p (t + k) W - windowSum p t W| <= k * (hi - lo)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.k_shift_span_upper_bound` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L141-L161

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.k_shift_span_upper_bound (p : Nat → Int) (lo hi : Int)
    (hbd : ∀ i, lo ≤ p i ∧ p i ≤ hi) (t W k : Nat) :
    iabs (windowSum p (t + k) W - windowSum p t W) ≤ (k : Int) * (hi - lo) := by sorry
