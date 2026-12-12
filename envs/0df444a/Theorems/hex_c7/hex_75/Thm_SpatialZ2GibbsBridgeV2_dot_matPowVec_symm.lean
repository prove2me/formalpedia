-- Prove2me | Theorems.hex_c7.hex_75.Thm_SpatialZ2GibbsBridgeV2_dot_matPowVec_symm
-- name    : SpatialZ2GibbsBridgeV2.dot_matPowVec_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:51:36.040959+00:00
-- url     : https://prove2.me/theorems/c775ca5a-9e4b-540a-aba7-537e4af3e654
-- title:
--   Dot mat Pow Vec symm (ARR-2026-2TTA0WSQBT89X964)
-- statement:
--   Formalized theorem `SpatialZ2GibbsBridgeV2.dot_matPowVec_symm` from **Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice** (`ARR-2026-2TTA0WSQBT89X964`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L262-L272

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.dot_matPowVec_symm (d : Nat) (K : Nat → Nat → Int)
    (hSym : ∀ i j, K i j = K j i) (n : Nat) (u v : Nat → Int) :
    dot d u (matPowVec d K n v) = dot d (matPowVec d K n u) v := by sorry
