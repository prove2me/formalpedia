-- Prove2me | Theorems.hex_8c.hex_8d.Thm_ApollonianDescartesCaseyGeometry_steiner_porism_rational_inversive_closures_n3_n4_n6
-- name    : ApollonianDescartesCaseyGeometry.steiner_porism_rational_inversive_closures_n3_n4_n6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:11:29.652562+00:00
-- url     : https://prove2.me/theorems/8c8d1518-6734-5fe0-a259-b51ca558e533
-- title:
--   Steiner porism rational inversive closures n3 n4 n6: **Theorem 20** (`steiner_porism_rational_inversive_closures_n3_n4_n6`):
-- statement:
--   **Theorem 20** (`steiner_porism_rational_inversive_closures_n3_n4_n6`):
--       Exact cleared polynomial Steiner Porism inversive-distance closures for `n = 3, 4, 6`:
--       (i) `n = 3` (`δ = 7`): `R^2 + r^2 - d^2 = 14*R*r ↔ (R - r)^2 = d^2 + 12*R*r`;
--       (ii) `n = 4` (`δ = 3`): `R^2 + r^2 - d^2 = 6*R*r ↔ (R - r)^2 = d^2 + 4*R*r`;
--       (iii) `n = 6` (`δ = 5/3`): `3*(R^2 + r^2 - d^2) = 10*R*r ↔ 3*(R - r)^2 = 3*d^2 + 4*R*r`,
--             certifying `d = 0 ∧ 0 < r ∧ r < R → R = 3*r` for the concentric 6-circle Steiner ring.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.steiner_porism_rational_inversive_closures_n3_n4_n6` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L767-L786

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.steiner_porism_rational_inversive_closures_n3_n4_n6 (R r d : Int) :
    (R ^ 2 + r ^ 2 - d ^ 2 = 14 * R * r ↔ (R - r) ^ 2 = d ^ 2 + 12 * R * r) ∧
    (R ^ 2 + r ^ 2 - d ^ 2 = 6 * R * r ↔ (R - r) ^ 2 = d ^ 2 + 4 * R * r) ∧
    (3 * (R ^ 2 + r ^ 2 - d ^ 2) = 10 * R * r ↔ 3 * (R - r) ^ 2 = 3 * d ^ 2 + 4 * R * r) ∧
    (3 * (R ^ 2 + r ^ 2 - d ^ 2) = 10 * R * r → d = 0 → 0 < r → r < R → R = 3 * r) := by sorry
