-- Prove2me | Theorems.hex_8e.hex_3b.Thm_NDLSpread_pairDiffSq_closed_aux
-- name    : NDLSpread.pairDiffSq_closed_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:14:51.67922+00:00
-- url     : https://prove2.me/theorems/8e3bd966-4c78-5cad-9c68-5fc6d13b9284
-- title:
--   Pair Diff Sq closed aux (ARR-2026-3WRZAWK3GB931ARP)
-- statement:
--   Formalized theorem `NDLSpread.pairDiffSq_closed_aux` from **Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian** (`ARR-2026-3WRZAWK3GB931ARP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L333-L350

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.pairDiffSq_closed_aux (xs ys : List Int) :
    pairDiffSq xs ys =
      (ys.length : Int) * sumSqInt xs - 2 * sumInt xs * sumInt ys + (xs.length : Int) * sumSqInt ys := by sorry
