-- Prove2me | Theorems.hex_83.hex_71.Thm_NDLEnergy_pairDiffSqRow_closed
-- name    : NDLEnergy.pairDiffSqRow_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:54:55.002269+00:00
-- url     : https://prove2.me/theorems/837197d7-1e79-5cbc-b5dc-5c67bd63cf5d
-- title:
--   Pair Diff Sq Row closed (ARR-2026-76AJ4D0BCG9N4TBM)
-- statement:
--   Formalized theorem `NDLEnergy.pairDiffSqRow_closed` from **Exact Universal Metric and Kantorovich Energy Laws for the Normalized Distance Laplacian and Symplectic Polar Extremizers** (`ARR-2026-76AJ4D0BCG9N4TBM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NormalizedDistanceLaplacianEnergyCore.lean` (`ARR-2026-76AJ4D0BCG9N4TBM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Metric and Kantorovich Energy Laws for the Normalized Distance Laplacian and Symplectic Polar Extremizers", AIRR.SCIENCE record ARR-2026-76AJ4D0BCG9N4TBM, https://airr.science/papers/ARR-2026-76AJ4D0BCG9N4TBM/ (DOI: 10.5281/zenodo.24731596) â€” src/lean/NormalizedDistanceLaplacianEnergyCore.lean#L44-L60

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem NDLEnergy.pairDiffSqRow_closed (a : Int) (ys : List Int) :
    pairDiffSqRow a ys = (ys.length : Int) * (a * a) - 2 * a * sumInt ys + sumSqInt ys := by sorry
