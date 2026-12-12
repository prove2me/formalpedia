-- Prove2me | Theorems.hex_90.hex_b2.Thm_TreeCoverHarmonicSharp_LHalf_unfold
-- name    : TreeCoverHarmonicSharp.LHalf_unfold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:04:00.771621+00:00
-- url     : https://prove2.me/theorems/90b200c2-21ef-594f-9bd4-50b50979c7e4
-- title:
--   LHalf unfold (ARR-2026-2PDWWYATA08QCSM9)
-- statement:
--   Formalized theorem `TreeCoverHarmonicSharp.LHalf_unfold` from **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L817-L827

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.LHalf_unfold (k : Nat) (hk : 25 ≤ k) :
    LHalf k = LHalf ((k + 1) / 2) + bGrid (k / 2) := by sorry
