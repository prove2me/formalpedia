-- Prove2me | Theorems.hex_cd.hex_b5.Thm_ApollonianDescartesCaseyGeometry_concyclic_four_by_four_det_equals_im_cross_ratio
-- name    : ApollonianDescartesCaseyGeometry.concyclic_four_by_four_det_equals_im_cross_ratio
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:10:48.173339+00:00
-- url     : https://prove2.me/theorems/cdb53713-31a6-5200-ad6b-9f333f645cec
-- title:
--   Concyclic four by four det equals im cross ratio: **Theorem 13** (`concyclic_four_by_four_det_equals_im_cross_ratio`):
-- statement:
--   **Theorem 13** (`concyclic_four_by_four_det_equals_im_cross_ratio`):
--       Exact algebraic identity equating the 4×4 paraboloid-lifting concyclicity determinant
--       `det [x_k^2 + y_k^2, x_k, y_k, 1]_{k=1}^4` to `Im((z₁ - z₂)*(z₃ - z₄)*conj((z₁ - z₄)*(z₂ - z₃)))`,
--       proving that the 4×4 lifting determinant vanishes iff the complex cross-ratio is real.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.concyclic_four_by_four_det_equals_im_cross_ratio` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L548-L561

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.concyclic_four_by_four_det_equals_im_cross_ratio (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    let u := cmul (csub (x1, y1) (x2, y2)) (csub (x3, y3) (x4, y4));
    let v := cmul (csub (x1, y1) (x4, y4)) (csub (x2, y2) (x3, y3));
    det4 (x1 ^ 2 + y1 ^ 2) x1 y1 1
         (x2 ^ 2 + y2 ^ 2) x2 y2 1
         (x3 ^ 2 + y3 ^ 2) x3 y3 1
         (x4 ^ 2 + y4 ^ 2) x4 y4 1
      = (cmul u (cconj v)).2 := by sorry
