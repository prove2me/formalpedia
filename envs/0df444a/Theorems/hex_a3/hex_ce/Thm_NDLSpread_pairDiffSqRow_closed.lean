-- Prove2me | Theorems.hex_a3.hex_ce.Thm_NDLSpread_pairDiffSqRow_closed
-- name    : NDLSpread.pairDiffSqRow_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:14:04.265783+00:00
-- url     : https://prove2.me/theorems/a3ce28ac-1ad7-5511-ac4e-16b6f24f1a59
-- title:
--   Pair Diff Sq Row closed (ARR-2026-3WRZAWK3GB931ARP)
-- statement:
--   Formalized theorem `NDLSpread.pairDiffSqRow_closed` from **Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian** (`ARR-2026-3WRZAWK3GB931ARP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L318-L331

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.pairDiffSqRow_closed (a : Int) (ys : List Int) :
    pairDiffSqRow a ys = (ys.length : Int) * (a * a) - 2 * a * sumInt ys + sumSqInt ys := by sorry
