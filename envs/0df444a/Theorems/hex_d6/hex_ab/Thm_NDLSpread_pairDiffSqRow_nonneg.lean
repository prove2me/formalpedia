-- Prove2me | Theorems.hex_d6.hex_ab.Thm_NDLSpread_pairDiffSqRow_nonneg
-- name    : NDLSpread.pairDiffSqRow_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:14:58.007597+00:00
-- url     : https://prove2.me/theorems/d6abaaa7-57d1-534e-b069-15177e6ef2f3
-- title:
--   Pair Diff Sq Row nonneg (ARR-2026-3WRZAWK3GB931ARP)
-- statement:
--   Formalized theorem `NDLSpread.pairDiffSqRow_nonneg` from **Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian** (`ARR-2026-3WRZAWK3GB931ARP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L352-L357

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.pairDiffSqRow_nonneg (a : Int) (ys : List Int) : 0 ≤ pairDiffSqRow a ys := by sorry
