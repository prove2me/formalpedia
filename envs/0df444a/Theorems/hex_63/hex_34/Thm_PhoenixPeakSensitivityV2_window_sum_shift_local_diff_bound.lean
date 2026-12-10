-- Prove2me | Theorems.hex_63.hex_34.Thm_PhoenixPeakSensitivityV2_window_sum_shift_local_diff_bound
-- name    : PhoenixPeakSensitivityV2.window_sum_shift_local_diff_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:42:55.180314+00:00
-- url     : https://prove2.me/theorems/6334042d-94f6-5377-8db7-81b8f19255fa
-- title:
--   Window sum shift local diff bound: Theorem 5 (Exact Local Window-Difference Bound):
-- statement:
--   Theorem 5 (Exact Local Window-Difference Bound):
--       For EVERY trace `p`, start `t`, window `W`, and shift `k`:
--       `|windowSum p (t + k) W - windowSum p t W| <= localShiftDiffSum p t k W`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.window_sum_shift_local_diff_bound` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L191-L206

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.window_sum_shift_local_diff_bound (p : Nat → Int) (t W k : Nat) :
    iabs (windowSum p (t + k) W - windowSum p t W) ≤ localShiftDiffSum p t k W := by sorry
