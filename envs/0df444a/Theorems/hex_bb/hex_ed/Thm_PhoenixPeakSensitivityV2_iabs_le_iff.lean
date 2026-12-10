-- Prove2me | Theorems.hex_bb.hex_ed.Thm_PhoenixPeakSensitivityV2_iabs_le_iff
-- name    : PhoenixPeakSensitivityV2.iabs_le_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:40:44.311437+00:00
-- url     : https://prove2.me/theorems/bbedf53d-47d2-59ed-b030-414f8f685c6d
-- title:
--   Iabs le iff (ARR-2026-719P30AK2R9AGVKP)
-- statement:
--   Formalized theorem `PhoenixPeakSensitivityV2.iabs_le_iff` from **How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial** (`ARR-2026-719P30AK2R9AGVKP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L40-L41

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.iabs_le_iff (x b : Int) : iabs x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by sorry
