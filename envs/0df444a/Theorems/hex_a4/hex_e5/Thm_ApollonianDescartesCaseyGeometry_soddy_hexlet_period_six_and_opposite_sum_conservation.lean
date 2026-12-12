-- Prove2me | Theorems.hex_a4.hex_e5.Thm_ApollonianDescartesCaseyGeometry_soddy_hexlet_period_six_and_opposite_sum_conservation
-- name    : ApollonianDescartesCaseyGeometry.soddy_hexlet_period_six_and_opposite_sum_conservation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:11:23.608386+00:00
-- url     : https://prove2.me/theorems/a4e5829c-8ebc-5500-b057-5f54c1a41be7
-- title:
--   Soddy hexlet period six and opposite sum conservation: **Theorem 19** (`soddy_hexlet_period_six_and_opposite_sum_conservation`):
-- statement:
--   **Theorem 19** (`soddy_hexlet_period_six_and_opposite_sum_conservation`):
--       Exact proof of Soddy's (1936) 6-sphere Hexlet theorem:
--       iterating the 3D Soddy-Gosset involution `h_{k+2} = A + B + C + h_{k+1} - h_k`
--       around core spheres `(A, B, C)`:
--       (i) preserves `Q₃(A, B, C, h_k, h_{k+1}) = Q₃(A, B, C, h₁, h₂)` at every step;
--       (ii) closes identically with exact period 6 (`h₇ = h₁ ∧ h₈ = h₂`);
--       (iii) conserves all three opposite-pair curvature sums
--             `h₁ + h₄ = h₂ + h₅ = h₃ + h₆ = 2*(A + B + C)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.soddy_hexlet_period_six_and_opposite_sum_conservation` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L740-L765

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.soddy_hexlet_period_six_and_opposite_sum_conservation (A B C h1 h2 : Int) :
    let S := A + B + C;
    let h3 := S + h2 - h1;
    let h4 := S + h3 - h2;
    let h5 := S + h4 - h3;
    let h6 := S + h5 - h4;
    let h7 := S + h6 - h5;
    let h8 := S + h7 - h6;
    soddyQ3 A B C h2 h3 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h3 h4 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h4 h5 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h5 h6 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h6 h1 = soddyQ3 A B C h1 h2 ∧
    h7 = h1 ∧ h8 = h2 ∧
    h1 + h4 = 2 * S ∧ h2 + h5 = 2 * S ∧ h3 + h6 = 2 * S := by sorry
