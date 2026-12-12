-- Prove2me | Theorems.hex_b6.hex_04.Thm_ApollonianDescartesCaseyGeometry_ford_circle_farey_tangency_and_mediant_descartes
-- name    : ApollonianDescartesCaseyGeometry.ford_circle_farey_tangency_and_mediant_descartes
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:12:05.192857+00:00
-- url     : https://prove2.me/theorems/b604ce29-61eb-58e8-802e-cb3995b1ebf1
-- title:
--   Ford circle farey tangency and mediant descartes: **Theorem 21** (`ford_circle_farey_tangency_and_mediant_descartes`):
-- statement:
--   **Theorem 21** (`ford_circle_farey_tangency_and_mediant_descartes`):
--       Exact Ford Circle Farey-neighbor tangency and mediant Descartes identity:
--       for Ford circles `F(p₁/q₁)` and `F(p₂/q₂)` (centers `(p_k/q_k, 1/(2*q_k^2))`, radii `1/(2*q_k^2)`):
--       (i) the cleared tangency deficit `(2*q₁*q₂*(p₁*q₂ - p₂*q₁))^2 + (q₂^2 - q₁^2)^2 - (q₂^2 + q₁^2)^2`
--           equals `4*q₁^2*q₂^2*((p₁*q₂ - p₂*q₁)^2 - 1)`, vanishing for `q₁, q₂ ≠ 0` iff `(p₁*q₂ - p₂*q₁)^2 = 1`;
--       (ii) the Farey mediant curvature `2*(q₁ + q₂)^2` satisfies Descartes' equation with the
--            real axis (`b₀ = 0`) identically: `Q₂(0, 2*q₁^2, 2*q₂^2, 2*(q₁ + q₂)^2) = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.ford_circle_farey_tangency_and_mediant_descartes` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L788-L819

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.ford_circle_farey_tangency_and_mediant_descartes (p1 q1 p2 q2 : Int) :
    (2 * q1 * q2 * (p1 * q2 - p2 * q1)) ^ 2 + (q2 ^ 2 - q1 ^ 2) ^ 2 - (q2 ^ 2 + q1 ^ 2) ^ 2
      = 4 * q1 ^ 2 * q2 ^ 2 * ((p1 * q2 - p2 * q1) ^ 2 - 1) ∧
    (q1 ≠ 0 → q2 ≠ 0 →
      ((2 * q1 * q2 * (p1 * q2 - p2 * q1)) ^ 2 + (q2 ^ 2 - q1 ^ 2) ^ 2 = (q2 ^ 2 + q1 ^ 2) ^ 2
        ↔ (p1 * q2 - p2 * q1) ^ 2 = 1)) ∧
    descartesQ2 0 (2 * q1 ^ 2) (2 * q2 ^ 2) (2 * (q1 + q2) ^ 2) = 0 := by sorry
