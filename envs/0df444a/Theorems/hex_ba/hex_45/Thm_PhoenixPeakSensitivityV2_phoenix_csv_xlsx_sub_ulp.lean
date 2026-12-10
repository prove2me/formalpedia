-- Prove2me | Theorems.hex_ba.hex_45.Thm_PhoenixPeakSensitivityV2_phoenix_csv_xlsx_sub_ulp
-- name    : PhoenixPeakSensitivityV2.phoenix_csv_xlsx_sub_ulp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:42:08.067029+00:00
-- url     : https://prove2.me/theorems/ba45de73-a1f5-52fd-89f1-3cff0818c2c8
-- title:
--   Phoenix csv xlsx sub ulp: Theorem 14 (CSV vs. XLSX Raw XML Serialization Sub-ULP Bounds — Zero Axioms):
-- statement:
--   Theorem 14 (CSV vs. XLSX Raw XML Serialization Sub-ULP Bounds — Zero Axioms):
--       Certifies both the global max raw XML-vs-CSV difference (`7 / 10^12 < 1 / 2^37`,
--       strictly below half an ULP for values >= `2^16 = 65536`) and the sub-`2^16` max difference
--       at row 130 (`4 / 10^12 < 1 / 2^37`, strictly below one ULP on `[2^15, 2^16)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.phoenix_csv_xlsx_sub_ulp` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L477-L484

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.phoenix_csv_xlsx_sub_ulp :
    qLt ⟨7, 1000000000000, by decide⟩ ⟨1, 137438953472, by decide⟩ ∧
    qLt ⟨4, 1000000000000, by decide⟩ ⟨1, 137438953472, by decide⟩ := by sorry
