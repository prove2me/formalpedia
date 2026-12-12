-- Prove2me | Theorems.hex_5f.hex_27.Thm_SpatialZ2GibbsBridgeV2_sumRange_mul_left
-- name    : SpatialZ2GibbsBridgeV2.sumRange_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:49:15.989391+00:00
-- url     : https://prove2.me/theorems/5f27574d-31b2-5186-a630-a96ca54bc99f
-- title:
--   Sum Range mul left (ARR-2026-2TTA0WSQBT89X964)
-- statement:
--   Formalized theorem `SpatialZ2GibbsBridgeV2.sumRange_mul_left` from **Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice** (`ARR-2026-2TTA0WSQBT89X964`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L52-L58

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by sorry
