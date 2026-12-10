-- Prove2me | Theorems.hex_b2.hex_7f.Thm_SpatialStringTensionCerts_multiplier_ge_one_pow
-- name    : SpatialStringTensionCerts.multiplier_ge_one_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:06:01.245962+00:00
-- url     : https://prove2.me/theorems/b27f4a2a-83cd-5f8e-915c-eac52212d4ec
-- title:
--   Multiplier ge one pow: Theorem 4: Exact monotone scaling of the Z_N-graded multiplier M = (N-1) B e^{a_0} >= 1:
-- statement:
--   Theorem 4: Exact monotone scaling of the Z_N-graded multiplier M = (N-1) B e^{a_0} >= 1:
--       whenever M >= 1 and q = r + 1 >= 1, M <= M^(r + 1) (justifying M * eta^q <= (M * eta)^q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpatialStringTensionCerts.multiplier_ge_one_pow` from `src/lean/SpatialStringTensionCerts.lean` (`ARR-2026-16A2T750539E8SKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Temperature Spatial String Tension Enclosures, All-beta_tau Z_N Column-Center Reduction, and Certified Area-Law Survival in d-Dimensional SU(N) Lat", AIRR.SCIENCE record ARR-2026-16A2T750539E8SKH, https://airr.science/papers/ARR-2026-16A2T750539E8SKH/ (DOI: 10.5281/zenodo.24649787) — src/lean/SpatialStringTensionCerts.lean#L56-L61

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem SpatialStringTensionCerts.multiplier_ge_one_pow (M r : Nat) (hM : 1 ≤ M) :
    M ≤ M ^ (r + 1) := by sorry
