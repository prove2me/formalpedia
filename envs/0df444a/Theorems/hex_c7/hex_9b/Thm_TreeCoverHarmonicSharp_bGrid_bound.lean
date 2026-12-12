-- Prove2me | Theorems.hex_c7.hex_9b.Thm_TreeCoverHarmonicSharp_bGrid_bound
-- name    : TreeCoverHarmonicSharp.bGrid_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:03:48.737981+00:00
-- url     : https://prove2.me/theorems/c79be741-ca2c-5d00-a43c-368b089b7fa8
-- title:
--   B Grid bound (ARR-2026-2PDWWYATA08QCSM9)
-- statement:
--   Formalized theorem `TreeCoverHarmonicSharp.bGrid_bound` from **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L701-L705

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.bGrid_bound (m : Nat) (hm : 1 ≤ m) :
    (bGrid m - 1) * (bGrid m - 1) + 3 ≤ 4 * m ∧
    (bGrid m / 2) * ((bGrid m + 1) / 2) ≥ m := by sorry
