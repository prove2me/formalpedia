-- Prove2me | Theorems.hex_d5.hex_d4.Thm_DominoTilingCore_laurent_divisibility_boost
-- name    : DominoTilingCore.laurent_divisibility_boost
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:44:08.453599+00:00
-- url     : https://prove2.me/theorems/d5d42773-104c-57b1-834d-6723e5acb1b6
-- title:
--   Laurent divisibility boost: Theorem 3 (Universal Polynomial Divisibility Boosting for Lattice Tilings):
-- statement:
--   Theorem 3 (Universal Polynomial Divisibility Boosting for Lattice Tilings):
--       For ALL x : Int and ALL a, b : Nat:
--         (a) (x - 1) | (x^b - 1); and
--         (b) (x^a - 1) | (x^(a*b) - 1) via the explicit geometric-series quotient geomSum (x^a) b!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DominoTilingCore.laurent_divisibility_boost` from `lean/DominoTilingCore.lean` (`ARR-2026-2R3DSVVJ2S9H5B1H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Integer Simultaneous Tiling, Hole-Move Repair, and Laurent Divisibility-Boosting Certificates for Dominoes Tiling a Common Figure", AIRR.SCIENCE record ARR-2026-2R3DSVVJ2S9H5B1H, https://airr.science/papers/ARR-2026-2R3DSVVJ2S9H5B1H/ (DOI: 10.5281/zenodo.24646497) â€” lean/DominoTilingCore.lean#L113-L123

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H

open DominoTilingCore

theorem DominoTilingCore.laurent_divisibility_boost (x : Int) (a b : Nat) :
    (x - 1) * geomSum x b = ipow x b - 1 ∧
    (ipow x a - 1) * geomSum (ipow x a) b = ipow x (a * b) - 1 := by sorry
