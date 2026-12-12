-- Prove2me | Theorems.hex_65.hex_48.Thm_ApollonianDescartesCaseyGeometry_radical_axis_concurrence_and_coaxal_power_pencil
-- name    : ApollonianDescartesCaseyGeometry.radical_axis_concurrence_and_coaxal_power_pencil
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:11:35.405408+00:00
-- url     : https://prove2.me/theorems/6548c984-fad8-515a-8cfb-c2a2859f02b9
-- title:
--   Radical axis concurrence and coaxal power pencil: **Theorem 24** (`radical_axis_concurrence_and_coaxal_power_pencil`):
-- statement:
--   **Theorem 24** (`radical_axis_concurrence_and_coaxal_power_pencil`):
--       Exact Monge radical-axis linearity, concurrence, and coaxal pencil conservation:
--       for three circles `C_k = (c_{kx}, c_{ky}; r_k)` with powers `P_k(x, y) = (x-c_{kx})^2 + (y-c_{ky})^2 - r_k^2`,
--       (i) the quadratic terms `x^2 + y^2` cancel identically, yielding the linear radical-axis form;
--       (ii) `(P₁ - P₂) + (P₂ - P₃) = P₁ - P₃` (if `P` lies on two radical axes, it lies on the third);
--       (iii) any weighted pencil combination satisfies `w₁*P₁ + w₂*P₂ = (w₁ + w₂)*P₁ + w₂*(P₂ - P₁)`,
--             so every point on the radical axis `P₁ = P₂` has identical power across the coaxal pencil
--             when `w₁ + w₂ = 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.radical_axis_concurrence_and_coaxal_power_pencil` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L984-L1004

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.radical_axis_concurrence_and_coaxal_power_pencil
    (px py c1x c1y r1 c2x c2y r2 c3x c3y r3 w1 w2 : Int) :
    let P1 := (px - c1x) ^ 2 + (py - c1y) ^ 2 - r1 ^ 2;
    let P2 := (px - c2x) ^ 2 + (py - c2y) ^ 2 - r2 ^ 2;
    let P3 := (px - c3x) ^ 2 + (py - c3y) ^ 2 - r3 ^ 2;
    (P1 - P2 = 2 * (c2x - c1x) * px + 2 * (c2y - c1y) * py
               + ((c1x ^ 2 + c1y ^ 2 - r1 ^ 2) - (c2x ^ 2 + c2y ^ 2 - r2 ^ 2))) ∧
    (P1 - P2) + (P2 - P3) = P1 - P3 ∧
    (P1 = P2 → P2 = P3 → P1 = P3) ∧
    w1 * P1 + w2 * P2 = (w1 + w2) * P1 + w2 * (P2 - P1) ∧
    (P1 = P2 → w1 + w2 = 1 → w1 * P1 + w2 * P2 = P1) := by sorry
