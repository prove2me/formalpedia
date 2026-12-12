-- Prove2me | Theorems.hex_9b.hex_17.Thm_ApollonianDescartesCaseyGeometry_all_d_darboux_polyspherical_inversive_distance
-- name    : ApollonianDescartesCaseyGeometry.all_d_darboux_polyspherical_inversive_distance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:10:22.030072+00:00
-- url     : https://prove2.me/theorems/9b17ae03-397d-5c24-8413-2588a915a4ba
-- title:
--   All d darboux polyspherical inversive distance: **Theorem 7** (`all_d_darboux_polyspherical_inversive_distance`):
-- statement:
--   **Theorem 7** (`all_d_darboux_polyspherical_inversive_distance`):
--       Universal all-dimension `d : Nat` Darboux polyspherical Minkowski isometry (`O(d+1, 1)`):
--       mapping a sphere `(c, r)` to cleared Darboux coordinates `(t₀, t₁, 2c) = (1 - ‖c‖^2 + r^2, 1 + ‖c‖^2 - r^2, 2c)`
--       with quadratic form `L(t₀, t₁, x) = t₀^2 + ‖x‖^2 - t₁^2` and bilinear form
--       `B_L = t₀₁*t₀₂ + 4*⟨c₁, c₂⟩ - t₁₁*t₁₂`:
--       (i) `L(v₁) = 4*r₁^2`;
--       (ii) `B_L(v₁, v₂) = 2*(r₁^2 + r₂^2 - ‖c₁ - c₂‖^2)`;
--       (iii) exact biconditionals for external tangency (`B_L = -4*r₁*r₂`), internal tangency
--             (`B_L = 4*r₁*r₂`), and orthogonality (`B_L = 0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.all_d_darboux_polyspherical_inversive_distance` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L331-L374

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.all_d_darboux_polyspherical_inversive_distance
    (c1 c2 : Nat → Int) (r1 r2 : Int) (d : Nat) :
    let n1 := sum1 (fun i => c1 i ^ 2) d;
    let n2 := sum1 (fun i => c2 i ^ 2) d;
    let dot12 := sum1 (fun i => c1 i * c2 i) d;
    let dist2 := sum1 (fun i => (c1 i - c2 i) ^ 2) d;
    let t01 := 1 - n1 + r1 ^ 2;
    let t11 := 1 + n1 - r1 ^ 2;
    let t02 := 1 - n2 + r2 ^ 2;
    let t12 := 1 + n2 - r2 ^ 2;
    let L1 := t01 ^ 2 + 4 * n1 - t11 ^ 2;
    let BL := t01 * t02 + 4 * dot12 - t11 * t12;
    L1 = 4 * r1 ^ 2 ∧
    BL = 2 * (r1 ^ 2 + r2 ^ 2 - dist2) ∧
    (BL = -4 * r1 * r2 ↔ dist2 = (r1 + r2) ^ 2) ∧
    (BL = 4 * r1 * r2 ↔ dist2 = (r1 - r2) ^ 2) ∧
    (BL = 0 ↔ dist2 = r1 ^ 2 + r2 ^ 2) := by sorry
