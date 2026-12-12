-- Prove2me | Theorems.hex_62.hex_a4.Thm_SpatialZ2GibbsBridgeV2_dot_congr_right
-- name    : SpatialZ2GibbsBridgeV2.dot_congr_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:51:01.153614+00:00
-- url     : https://prove2.me/theorems/62a4c8a3-e011-5361-af59-c0c341f6d00c
-- title:
--   Dot congr right (ARR-2026-2TTA0WSQBT89X964)
-- statement:
--   Formalized theorem `SpatialZ2GibbsBridgeV2.dot_congr_right` from **Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice** (`ARR-2026-2TTA0WSQBT89X964`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L171-L175

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.dot_congr_right {d : Nat} {u v v' : Nat → Int}
    (h : ∀ i, i < d → v i = v' i) : dot d u v = dot d u v' := by sorry
