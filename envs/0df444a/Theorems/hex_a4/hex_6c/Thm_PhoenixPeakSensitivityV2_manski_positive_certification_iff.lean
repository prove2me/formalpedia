-- Prove2me | Theorems.hex_a4.hex_6c.Thm_PhoenixPeakSensitivityV2_manski_positive_certification_iff
-- name    : PhoenixPeakSensitivityV2.manski_positive_certification_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:43:30.737354+00:00
-- url     : https://prove2.me/theorems/a46ccad0-1f95-59ae-8416-12c1eb20f771
-- title:
--   Manski positive certification iff: Theorem 12 (Exact Necessary & Sufficient Certification Criterion on Discrete Clock Radius `Δ`):
-- statement:
--   Theorem 12 (Exact Necessary & Sufficient Certification Criterion on Discrete Clock Radius `Δ`):
--       Strictly positive avoided peak load `cf - windowSum p idx W > 0` holds across ALL counterfactuals
--       in `[refSum - epsLo, refSum + epsHi]` and ALL discrete shifted windows `idx ∈ [t0 - Δ, t0 + Δ]`
--       IF AND ONLY IF `windowMaxOverRadius p t0 W Δ < refSum - epsLo`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.manski_positive_certification_iff` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L427-L444

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.manski_positive_certification_iff (p : Nat → Int) (refSum epsLo epsHi : Int)
    (t0 W Δ : Nat) (helo : 0 ≤ epsLo) (hehi : 0 ≤ epsHi) :
    (∀ cf : Int, ∀ idx : Nat,
      refSum - epsLo ≤ cf → cf ≤ refSum + epsHi → t0 - Δ ≤ idx → idx ≤ t0 + Δ →
      0 < cf - windowSum p idx W) ↔
    windowMaxOverRadius p t0 W Δ < refSum - epsLo := by sorry
