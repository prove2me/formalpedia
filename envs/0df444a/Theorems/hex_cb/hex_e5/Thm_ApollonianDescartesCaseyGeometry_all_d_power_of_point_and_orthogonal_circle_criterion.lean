-- Prove2me | Theorems.hex_cb.hex_e5.Thm_ApollonianDescartesCaseyGeometry_all_d_power_of_point_and_orthogonal_circle_criterion
-- name    : ApollonianDescartesCaseyGeometry.all_d_power_of_point_and_orthogonal_circle_criterion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:11:40.972259+00:00
-- url     : https://prove2.me/theorems/cbe5ade0-ed60-5729-819e-6f8b30f31c8d
-- title:
--   All d power of point and orthogonal circle criterion: **Theorem 25** (`all_d_power_of_point_and_orthogonal_circle_criterion`):
-- statement:
--   **Theorem 25** (`all_d_power_of_point_and_orthogonal_circle_criterion`):
--       Universal all-dimension `d : Nat` Stewart-Apollonius midpoint-power identity and orthogonal
--       sphere power criterion:
--       for any `P, A, B : Nat → Int` in `Z^d` and radii `r, r₂ : Int`,
--       (i) `2*(‖P - A‖^2 + ‖P - B‖^2) = ‖2*P - (A + B)‖^2 + ‖A - B‖^2`;
--       (ii) for any radius `r`, the average power of `A` and `B` relative to `(P; r)` equals
--            the midpoint power plus one-quarter squared chord length (cleared by 4):
--            `2*((‖P - A‖^2 - r^2) + (‖P - B‖^2 - r^2)) = (‖2*P - (A + B)‖^2 - 4*r^2) + ‖A - B‖^2`;
--       (iii) two spheres `(P; r)` and `(A; r₂)` are orthogonal (`‖P - A‖^2 = r^2 + r₂^2`) iff
--             the power of center `A` with respect to `(P; r)` equals `r₂^2` (equivalently, the
--             power of center `P` with respect to `(A; r₂)` equals `r^2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.all_d_power_of_point_and_orthogonal_circle_criterion` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L1006-L1035

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.all_d_power_of_point_and_orthogonal_circle_criterion
    (P A B : Nat → Int) (r r2 : Int) (d : Nat) :
    let dPA := sum1 (fun i => (P i - A i) ^ 2) d;
    let dPB := sum1 (fun i => (P i - B i) ^ 2) d;
    let dAB := sum1 (fun i => (A i - B i) ^ 2) d;
    let d2PM := sum1 (fun i => (2 * P i - A i - B i) ^ 2) d;
    2 * (dPA + dPB) = d2PM + dAB ∧
    2 * ((dPA - r ^ 2) + (dPB - r ^ 2)) = (d2PM - 4 * r ^ 2) + dAB ∧
    (dPA = r ^ 2 + r2 ^ 2 ↔ dPA - r ^ 2 = r2 ^ 2) ∧
    (dPA = r ^ 2 + r2 ^ 2 ↔ dPA - r2 ^ 2 = r ^ 2) := by sorry
