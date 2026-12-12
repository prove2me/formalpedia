-- Prove2me | Theorems.hex_d4.hex_16.Thm_ApollonianDescartesCaseyGeometry_all_d_apollonius_orthogonal_circle_pencil
-- name    : ApollonianDescartesCaseyGeometry.all_d_apollonius_orthogonal_circle_pencil
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:10:41.951337+00:00
-- url     : https://prove2.me/theorems/d4162c45-e43a-52bd-afb6-9fad8193a6d3
-- title:
--   All d apollonius orthogonal circle pencil: **Theorem 11** (`all_d_apollonius_orthogonal_circle_pencil`):
-- statement:
--   **Theorem 11** (`all_d_apollonius_orthogonal_circle_pencil`):
--       Universal all-dimension `d : Nat` Apollonius orthogonal sphere pencil identity:
--       the cleared orthogonality deficit between the Apollonius sphere `‖P - A‖^2 = k^2*‖P - B‖^2`
--       (center `(A - k^2*B)/(1 - k^2)`, radius² `k^2*‖A - B‖^2/(1 - k^2)^2`) and any sphere centered
--       at `C₀` through `A` equals `-k^2*(1 - k^2)*(‖C₀ - B‖^2 - ‖C₀ - A‖^2)`, vanishing identically
--       for every sphere passing through both `A` and `B` (`‖C₀ - A‖^2 = ‖C₀ - B‖^2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.all_d_apollonius_orthogonal_circle_pencil` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L470-L496

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.all_d_apollonius_orthogonal_circle_pencil
    (A B C0 : Nat → Int) (k : Int) (d : Nat) :
    let dAB := sum1 (fun i => (A i - B i) ^ 2) d;
    let dCA := sum1 (fun i => (C0 i - A i) ^ 2) d;
    let dCB := sum1 (fun i => (C0 i - B i) ^ 2) d;
    let orth := sum1 (fun i => ((A i - k ^ 2 * B i) - (1 - k ^ 2) * C0 i) ^ 2) d
        - k ^ 2 * dAB - (1 - k ^ 2) ^ 2 * dCA;
    orth = -k ^ 2 * (1 - k ^ 2) * (dCB - dCA) ∧
    (dCA = dCB → orth = 0) := by sorry
