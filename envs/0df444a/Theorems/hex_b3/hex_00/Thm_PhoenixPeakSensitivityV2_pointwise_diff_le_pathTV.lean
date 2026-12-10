-- Prove2me | Theorems.hex_b3.hex_00.Thm_PhoenixPeakSensitivityV2_pointwise_diff_le_pathTV
-- name    : PhoenixPeakSensitivityV2.pointwise_diff_le_pathTV
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:43:01.481744+00:00
-- url     : https://prove2.me/theorems/b3002d7b-615f-518d-8ca0-44d851f5039b
-- title:
--   Pointwise diff le path TV: Lemma L: pointwise variation is bounded by path total variation
-- statement:
--   Lemma L: pointwise variation is bounded by path total variation.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.pointwise_diff_le_pathTV` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L208-L220

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.pointwise_diff_le_pathTV (p : Nat → Int) (x L : Nat) :
    iabs (p (x + L) - p x) ≤ pathTV p x L := by sorry
