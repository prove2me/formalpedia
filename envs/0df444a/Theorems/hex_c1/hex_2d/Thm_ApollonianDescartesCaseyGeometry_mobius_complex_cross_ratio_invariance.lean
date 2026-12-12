-- Prove2me | Theorems.hex_c1.hex_2d.Thm_ApollonianDescartesCaseyGeometry_mobius_complex_cross_ratio_invariance
-- name    : ApollonianDescartesCaseyGeometry.mobius_complex_cross_ratio_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:10:36.244208+00:00
-- url     : https://prove2.me/theorems/c12d1216-536a-5ed5-aa53-bee4d9f632ec
-- title:
--   Mobius complex cross ratio invariance: **Theorem 10** (`mobius_complex_cross_ratio_invariance`):
-- statement:
--   **Theorem 10** (`mobius_complex_cross_ratio_invariance`):
--       Exact complex polynomial proof of Mobius cross-ratio invariance over `Z[i]`:
--       for `f(z) = (α*z + β)/(γ*z + δ)` with determinant `Δ = α*δ - β*γ`,
--       (i) the cleared difference `(α*z₁+β)*(γ*z₂+δ) - (α*z₂+β)*(γ*z₁+δ) = Δ*(z₁ - z₂)`;
--       (ii) both the cleared cross-ratio numerator and denominator scale identically by `Δ^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.mobius_complex_cross_ratio_invariance` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L438-L468

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.mobius_complex_cross_ratio_invariance
    (α β γ δ z1 z2 z3 z4 : Int × Int) :
    let Δ := csub (cmul α δ) (cmul β γ);
    let mdiff := fun u v : Int × Int =>
      csub (cmul (cadd (cmul α u) β) (cadd (cmul γ v) δ))
           (cmul (cadd (cmul α v) β) (cadd (cmul γ u) δ));
    mdiff z1 z2 = cmul Δ (csub z1 z2) ∧
    cmul (mdiff z1 z3) (mdiff z2 z4) = cmul (cmul Δ Δ) (cmul (csub z1 z3) (csub z2 z4)) ∧
    cmul (mdiff z1 z4) (mdiff z2 z3) = cmul (cmul Δ Δ) (cmul (csub z1 z4) (csub z2 z3)) := by sorry
