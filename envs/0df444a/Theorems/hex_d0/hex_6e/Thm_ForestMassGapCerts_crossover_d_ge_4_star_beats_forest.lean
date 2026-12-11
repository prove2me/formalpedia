-- Prove2me | Theorems.hex_d0.hex_6e.Thm_ForestMassGapCerts_crossover_d_ge_4_star_beats_forest
-- name    : ForestMassGapCerts.crossover_d_ge_4_star_beats_forest
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:44:00.256874+00:00
-- url     : https://prove2.me/theorems/d06e323e-cda2-5f6f-9c39-6284db290efe
-- title:
--   Crossover d ge 4 star beats forest: Universal Dimension d >= 4 Crossover: for ALL d >= 4, at c = 1/(6d-12),
-- statement:
--   Universal Dimension d >= 4 Crossover: for ALL d >= 4, at c = 1/(6d-12),
--       the d-dimensional even-vertex star STRICTLY contracts!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForestMassGapCerts.crossover_d_ge_4_star_beats_forest` from `src/lean/ForestMassGapCerts.lean` (`ARR-2026-641N51J0VR9NGAYK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Forward-Forest Gauge Fixing, Bakry-Emery-Weingarten Wasserstein Contraction, and Strong-Coupling Mass-Gap Thresholds for d-Dimensional SU(N) Wilson Lat", AIRR.SCIENCE record ARR-2026-641N51J0VR9NGAYK, https://airr.science/papers/ARR-2026-641N51J0VR9NGAYK/ (DOI: 10.5281/zenodo.24644538) — src/lean/ForestMassGapCerts.lean#L175-L215

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem ForestMassGapCerts.crossover_d_ge_4_star_beats_forest (d : Nat) (hd : d >= 4) :
    starContracts d 1 (6 * d - 12) := by sorry
