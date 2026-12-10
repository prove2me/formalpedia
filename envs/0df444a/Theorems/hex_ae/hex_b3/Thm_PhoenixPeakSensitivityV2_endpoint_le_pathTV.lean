-- Prove2me | Theorems.hex_ae.hex_b3.Thm_PhoenixPeakSensitivityV2_endpoint_le_pathTV
-- name    : PhoenixPeakSensitivityV2.endpoint_le_pathTV
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:43:54.133878+00:00
-- url     : https://prove2.me/theorems/aeb3b765-9525-53f9-abc0-87ee0ef536ea
-- title:
--   Endpoint le path TV: Theorem 6 (Total-Variation Endpoint Bound):
-- statement:
--   Theorem 6 (Total-Variation Endpoint Bound):
--       For EVERY trace `p`, start `t`, and window `W`:
--       `|windowSum p (t + 1) W - windowSum p t W| <= pathTV p t W`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.endpoint_le_pathTV` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L222-L228

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.endpoint_le_pathTV (p : Nat → Int) (t W : Nat) :
    iabs (windowSum p (t + 1) W - windowSum p t W) ≤ pathTV p t W := by sorry
