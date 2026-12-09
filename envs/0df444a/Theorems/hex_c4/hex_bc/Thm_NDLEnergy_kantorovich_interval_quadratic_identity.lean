-- Prove2me | Theorems.hex_c4.hex_bc.Thm_NDLEnergy_kantorovich_interval_quadratic_identity
-- name    : NDLEnergy.kantorovich_interval_quadratic_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:55:24.581455+00:00
-- url     : https://prove2.me/theorems/c4bc5be5-3239-5a19-86ac-80083930c8e3
-- title:
--   Kantorovich interval quadratic identity: Theorem 5 (Kantorovich Pointwise Interval Identity):
-- statement:
--   Theorem 5 (Kantorovich Pointwise Interval Identity):
--   For any aspect ratio `D` and normalized weight `d`,
--   `(D + 1) * d - D - d^2 = (D - d) * (d - 1)`, which is nonnegative whenever `1 <= d <= D`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLEnergy.kantorovich_interval_quadratic_identity` from `src/lean/NormalizedDistanceLaplacianEnergyCore.lean` (`ARR-2026-76AJ4D0BCG9N4TBM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Metric and Kantorovich Energy Laws for the Normalized Distance Laplacian and Symplectic Polar Extremizers", AIRR.SCIENCE record ARR-2026-76AJ4D0BCG9N4TBM, https://airr.science/papers/ARR-2026-76AJ4D0BCG9N4TBM/ (DOI: 10.5281/zenodo.24731596) â€” src/lean/NormalizedDistanceLaplacianEnergyCore.lean#L193-L213

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem NDLEnergy.kantorovich_interval_quadratic_identity (D d : Int) :
    (D + 1) * d - D - d * d = (D - d) * (d - 1) ∧
      (1 ≤ d → d ≤ D → 0 ≤ (D + 1) * d - D - d * d) := by sorry
