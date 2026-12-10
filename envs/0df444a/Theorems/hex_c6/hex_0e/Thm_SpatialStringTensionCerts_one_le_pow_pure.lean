-- Prove2me | Theorems.hex_c6.hex_0e.Thm_SpatialStringTensionCerts_one_le_pow_pure
-- name    : SpatialStringTensionCerts.one_le_pow_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:05:23.832832+00:00
-- url     : https://prove2.me/theorems/c60e95ef-a1dc-57eb-9981-c4d966e7d092
-- title:
--   One le pow pure: Helper: M >= 1 implies 1 <= M ^ r for all r
-- statement:
--   Helper: M >= 1 implies 1 <= M ^ r for all r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpatialStringTensionCerts.one_le_pow_pure` from `src/lean/SpatialStringTensionCerts.lean` (`ARR-2026-16A2T750539E8SKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Temperature Spatial String Tension Enclosures, All-beta_tau Z_N Column-Center Reduction, and Certified Area-Law Survival in d-Dimensional SU(N) Lat", AIRR.SCIENCE record ARR-2026-16A2T750539E8SKH, https://airr.science/papers/ARR-2026-16A2T750539E8SKH/ (DOI: 10.5281/zenodo.24649787) — src/lean/SpatialStringTensionCerts.lean#L45-L49

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem SpatialStringTensionCerts.one_le_pow_pure (M r : Nat) (hM : 1 ≤ M) : 1 ≤ M ^ r := by sorry
