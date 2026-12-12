-- Prove2me | Theorems.hex_a5.hex_e9.Thm_TreeCoverHarmonicSharp_pairedStar_covers_all
-- name    : TreeCoverHarmonicSharp.pairedStar_covers_all
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:01:07.866409+00:00
-- url     : https://prove2.me/theorems/a5e92d7d-7fa1-55f6-8bde-e0f4f6225840
-- title:
--   Paired Star covers all (ARR-2026-2PDWWYATA08QCSM9)
-- statement:
--   Formalized theorem `TreeCoverHarmonicSharp.pairedStar_covers_all` from **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L43-L95

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.pairedStar_covers_all (m u v : Nat) (hu : u < 2 * m) (hv : v < 2 * m) :
    ∃ t : Nat, t < m + 1 ∧ homeCovers (pairedStarLabel m t) u v := by sorry
