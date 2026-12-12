-- Prove2me | Theorems.hex_af.hex_96.Thm_ApollonianDescartesCaseyGeometry_euler_chapple_and_fuss_n4_bicentric_sos
-- name    : ApollonianDescartesCaseyGeometry.euler_chapple_and_fuss_n4_bicentric_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:12:10.994294+00:00
-- url     : https://prove2.me/theorems/af9652b2-f54c-5bed-91f4-b2ac16b9465d
-- title:
--   Euler chapple and fuss n4 bicentric sos: **Theorem 22** (`euler_chapple_and_fuss_n4_bicentric_sos`):
-- statement:
--   **Theorem 22** (`euler_chapple_and_fuss_n4_bicentric_sos`):
--       Exact bicentric closure inequalities for triangles (`n = 3`, Euler-Chapple) and
--       bicentric quadrilaterals (`n = 4`, Fuss 1798):
--       (i) `R^2 - 2*R*r = d^2` with `0 < R` implies `2*r ≤ R` (equality iff `d = 0`);
--       (ii) `(R^2 - d^2)^2 = 2*r^2*(R^2 + d^2)` yields the exact SOS deficit
--            `(R^2 - 2*r^2)*(R^2 + d^2) = d^2*(3*R^2 - d^2)`, implying `2*r^2 ≤ R^2`
--            (equality iff `d = 0`) whenever `0 < R` and `0 ≤ d ≤ R`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.euler_chapple_and_fuss_n4_bicentric_sos` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L826-L889

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.euler_chapple_and_fuss_n4_bicentric_sos (R r d : Int) (hR : 0 < R) :
    (R ^ 2 - 2 * R * r = d ^ 2 → 2 * r ≤ R ∧ (2 * r = R ↔ d = 0)) ∧
    ((R ^ 2 - 2 * r ^ 2) * (R ^ 2 + d ^ 2) - d ^ 2 * (3 * R ^ 2 - d ^ 2)
      = (R ^ 2 - d ^ 2) ^ 2 - 2 * r ^ 2 * (R ^ 2 + d ^ 2)) ∧
    ((R ^ 2 - d ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + d ^ 2) → 0 ≤ d → d ≤ R →
      2 * r ^ 2 ≤ R ^ 2 ∧ (2 * r ^ 2 = R ^ 2 ↔ d = 0)) := by sorry
