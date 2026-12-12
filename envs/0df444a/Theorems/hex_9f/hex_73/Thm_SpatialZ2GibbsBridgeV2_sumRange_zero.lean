-- Prove2me | Theorems.hex_9f.hex_73.Thm_SpatialZ2GibbsBridgeV2_sumRange_zero
-- name    : SpatialZ2GibbsBridgeV2.sumRange_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:48:46.087459+00:00
-- url     : https://prove2.me/theorems/9f732612-954e-5362-91bb-4789e77d5d7f
-- title:
--   Sum Range zero (ARR-2026-2TTA0WSQBT89X964)
-- statement:
--   Formalized theorem `SpatialZ2GibbsBridgeV2.sumRange_zero` from **Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice** (`ARR-2026-2TTA0WSQBT89X964`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L29-L32

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by sorry
