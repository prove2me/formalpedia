-- Prove2me | Theorems.hex_73.hex_f6.Thm_TreeCoverHarmonicSharp_hasElem_iff
-- name    : TreeCoverHarmonicSharp.hasElem_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:01:51.888592+00:00
-- url     : https://prove2.me/theorems/73f6f053-13f7-5f4c-8363-4315c82aedac
-- title:
--   Has Elem iff (ARR-2026-2PDWWYATA08QCSM9)
-- statement:
--   Formalized theorem `TreeCoverHarmonicSharp.hasElem_iff` from **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L194-L216

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.hasElem_iff (x : Nat) : ∀ xs : List Nat, hasElem x xs = true ↔ x ∈ xs := by sorry
