-- Prove2me | Theorems.hex_be.hex_76.Thm_NDLSpread_ky_fan_cauchy_schwarz_list
-- name    : NDLSpread.ky_fan_cauchy_schwarz_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:15:16.971346+00:00
-- url     : https://prove2.me/theorems/be760058-42d0-544f-807a-28d189384549
-- title:
--   Ky fan cauchy schwarz list (ARR-2026-3WRZAWK3GB931ARP)
-- statement:
--   Formalized theorem `NDLSpread.ky_fan_cauchy_schwarz_list` from **Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian** (`ARR-2026-3WRZAWK3GB931ARP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L366-L371

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.ky_fan_cauchy_schwarz_list (xs : List Int) :
    sumInt xs * sumInt xs ≤ (xs.length : Int) * sumSqInt xs := by sorry
