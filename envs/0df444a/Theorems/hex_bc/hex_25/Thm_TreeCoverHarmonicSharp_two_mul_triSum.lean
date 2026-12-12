-- Prove2me | Theorems.hex_bc.hex_25.Thm_TreeCoverHarmonicSharp_two_mul_triSum
-- name    : TreeCoverHarmonicSharp.two_mul_triSum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:01:31.333304+00:00
-- url     : https://prove2.me/theorems/bc256887-6304-5484-a651-989cf535afab
-- title:
--   Two mul tri Sum (ARR-2026-2PDWWYATA08QCSM9)
-- statement:
--   Formalized theorem `TreeCoverHarmonicSharp.two_mul_triSum` from **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L132-L141

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.two_mul_triSum (m : Nat) : 2 * triSum m = m * (m + 1) := by sorry
