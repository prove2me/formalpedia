-- Prove2me | Theorems.hex_c6.hex_c8.Thm_DominoTilingCore_geomSum_identity
-- name    : DominoTilingCore.geomSum_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:44:00.204338+00:00
-- url     : https://prove2.me/theorems/c6c83094-bc54-5efc-b859-ebebf953dc2e
-- title:
--   Geom Sum identity: Helper: exact geometric-series telescoping (z - 1) * geomSum z b = z^b - 1
-- statement:
--   Helper: exact geometric-series telescoping (z - 1) * geomSum z b = z^b - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DominoTilingCore.geomSum_identity` from `lean/DominoTilingCore.lean` (`ARR-2026-2R3DSVVJ2S9H5B1H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Integer Simultaneous Tiling, Hole-Move Repair, and Laurent Divisibility-Boosting Certificates for Dominoes Tiling a Common Figure", AIRR.SCIENCE record ARR-2026-2R3DSVVJ2S9H5B1H, https://airr.science/papers/ARR-2026-2R3DSVVJ2S9H5B1H/ (DOI: 10.5281/zenodo.24646497) â€” lean/DominoTilingCore.lean#L97-L111

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H

open DominoTilingCore

theorem DominoTilingCore.geomSum_identity (z : Int) (b : Nat) :
    (z - 1) * geomSum z b = ipow z b - 1 := by sorry
