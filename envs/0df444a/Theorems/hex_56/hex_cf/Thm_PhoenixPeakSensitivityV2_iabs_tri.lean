-- Prove2me | Theorems.hex_56.hex_cf.Thm_PhoenixPeakSensitivityV2_iabs_tri
-- name    : PhoenixPeakSensitivityV2.iabs_tri
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:40:55.30833+00:00
-- url     : https://prove2.me/theorems/56cf622a-eeaa-51d0-ba4e-857d6d7dd75b
-- title:
--   Iabs tri (ARR-2026-719P30AK2R9AGVKP)
-- statement:
--   Formalized theorem `PhoenixPeakSensitivityV2.iabs_tri` from **How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial** (`ARR-2026-719P30AK2R9AGVKP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L43-L44

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.iabs_tri (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by sorry
