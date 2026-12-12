-- Prove2me | Theorems.hex_b1.hex_56.Thm_ApollonianDescartesCaseyGeometry_fuss_n6_bicentric_hexagon_exact_bound
-- name    : ApollonianDescartesCaseyGeometry.fuss_n6_bicentric_hexagon_exact_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:12:17.768082+00:00
-- url     : https://prove2.me/theorems/b156591a-5499-532d-8aeb-5e82bbbb9f1c
-- title:
--   Fuss n6 bicentric hexagon exact bound: **Theorem 23** (`fuss_n6_bicentric_hexagon_exact_bound`):
-- statement:
--   **Theorem 23** (`fuss_n6_bicentric_hexagon_exact_bound`):
--       Exact Fuss (1798) bicentric hexagon (`n = 6`) closure identity, `(u, v)` normal form,
--       and positive-coefficient polynomial proof of the sharp bound `4*r^2 ≤ 3*R^2` (equality iff `d = 0`):
--       writing `F₆ = 3*(R^2-d^2)^4 - 4*r^2*(R^2+d^2)*(R^2-d^2)^2 - 16*r^4*d^2*R^2` and `t = R^2 - d^2`,
--       (i) `4*F₆ + 12*d^2*(6*t^3 + 11*t^2*d^2 + 9*t*d^4 + 3*d^6)
--            = (3*R^2 - 4*r^2) * (4*(R^2 + d^2)*t^2 + 4*d^2*R^2*(3*R^2 + 4*r^2))`;
--       (ii) under `R = u + v`, `d = u - v`, `r = 2*u*v`, `F₆ = 256*u^4*v^4*(3 - 2*(u^2+v^2) - (u^2-v^2)^2)`;
--       (iii) if `F₆ = 0`, `0 ≤ d < R`, then `4*r^2 ≤ 3*R^2` with equality iff `d = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.fuss_n6_bicentric_hexagon_exact_bound` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L891-L982

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.fuss_n6_bicentric_hexagon_exact_bound (R r d u v : Int) :
    let F6 := fun RR rr dd : Int =>
      3 * (RR ^ 2 - dd ^ 2) ^ 4 - 4 * rr ^ 2 * (RR ^ 2 + dd ^ 2) * (RR ^ 2 - dd ^ 2) ^ 2
        - 16 * rr ^ 4 * dd ^ 2 * RR ^ 2;
    let t := R ^ 2 - d ^ 2;
    4 * F6 R r d + 12 * d ^ 2 * (6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6)
      = (3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2)) ∧
    F6 (u + v) (2 * u * v) (u - v) = 256 * u ^ 4 * v ^ 4 * (3 - 2 * (u ^ 2 + v ^ 2) - (u ^ 2 - v ^ 2) ^ 2) ∧
    (F6 R r d = 0 → 0 ≤ d → d < R → 4 * r ^ 2 ≤ 3 * R ^ 2 ∧ (4 * r ^ 2 = 3 * R ^ 2 ↔ d = 0)) := by sorry
