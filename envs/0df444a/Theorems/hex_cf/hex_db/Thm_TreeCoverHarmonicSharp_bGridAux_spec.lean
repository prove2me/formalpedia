-- Prove2me | Theorems.hex_cf.hex_db.Thm_TreeCoverHarmonicSharp_bGridAux_spec
-- name    : TreeCoverHarmonicSharp.bGridAux_spec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:02:38.09341+00:00
-- url     : https://prove2.me/theorems/cfdba01d-5080-5377-bb43-c9a95a98378e
-- title:
--   B Grid Aux spec (ARR-2026-2PDWWYATA08QCSM9)
-- statement:
--   Formalized theorem `TreeCoverHarmonicSharp.bGridAux_spec` from **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L665-L699

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.bGridAux_spec (m fuel s : Nat) (hm : 1 ≤ m)
    (hfuel : 2 * m + 2 ≤ s + fuel)
    (hprev : ∀ t, t < s → (t / 2) * ((t + 1) / 2) < m) :
    1 ≤ bGridAux m fuel s ∧
    ((bGridAux m fuel s - 1) / 2) * (bGridAux m fuel s / 2) < m ∧
    (bGridAux m fuel s / 2) * ((bGridAux m fuel s + 1) / 2) ≥ m := by sorry
