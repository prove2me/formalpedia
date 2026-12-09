-- Prove2me | Theorems.hex_d4.hex_87.Thm_DistanceLaplacianBrouwerCore_quarter_square_floor_ge
-- name    : DistanceLaplacianBrouwerCore.quarter_square_floor_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:59:45.150945+00:00
-- url     : https://prove2.me/theorems/d487f7c0-87b8-585c-b228-ff5870311a0e
-- title:
--   Quarter square floor ge: Floor identity: D^2 <= 4 * floor((D+1)^2 / 4) for every Nat D
-- statement:
--   Floor identity: D^2 <= 4 * floor((D+1)^2 / 4) for every Nat D.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianBrouwerCore.quarter_square_floor_ge` from `src/lean/DistanceLaplacianBrouwerCore.lean` (`ARR-2026-5VQH8XHREM9JRBJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Refutation, Exact Continuum Excess, and Sharp Diameter Thresholds for the Distance Laplacian Brouwer Conjecture", AIRR.SCIENCE record ARR-2026-5VQH8XHREM9JRBJD, https://airr.science/papers/ARR-2026-5VQH8XHREM9JRBJD/ (DOI: 10.5281/zenodo.24731163) â€” src/lean/DistanceLaplacianBrouwerCore.lean#L197-L223

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem DistanceLaplacianBrouwerCore.quarter_square_floor_ge (D : Nat) : D * D ≤ 4 * ((D + 1) * (D + 1) / 4) := by sorry
