-- Prove2me | Theorems.hex_8a.hex_44.Thm_NDLEnergy_sq_nonneg_int
-- name    : NDLEnergy.sq_nonneg_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:54:45.27537+00:00
-- url     : https://prove2.me/theorems/8a44327f-e32e-573a-a325-db38abb322a9
-- title:
--   Sq nonneg int: ! ### 1. Exact Helper Lemmas over `Int` and `List`
-- statement:
--   ! ### 1. Exact Helper Lemmas over `Int` and `List`
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLEnergy.sq_nonneg_int` from `src/lean/NormalizedDistanceLaplacianEnergyCore.lean` (`ARR-2026-76AJ4D0BCG9N4TBM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Metric and Kantorovich Energy Laws for the Normalized Distance Laplacian and Symplectic Polar Extremizers", AIRR.SCIENCE record ARR-2026-76AJ4D0BCG9N4TBM, https://airr.science/papers/ARR-2026-76AJ4D0BCG9N4TBM/ (DOI: 10.5281/zenodo.24731596) â€” src/lean/NormalizedDistanceLaplacianEnergyCore.lean#L17-L23

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem NDLEnergy.sq_nonneg_int (x : Int) : 0 ≤ x * x := by sorry
