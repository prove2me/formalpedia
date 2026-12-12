-- Prove2me | Theorems.hex_90.hex_ae.Thm_ApollonianDescartesCaseyGeometry_miquel_four_circle_cross_ratio_product_identity
-- name    : ApollonianDescartesCaseyGeometry.miquel_four_circle_cross_ratio_product_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:11:05.930216+00:00
-- url     : https://prove2.me/theorems/90ae9c8f-31f2-5fd2-b328-ec102cc086fb
-- title:
--   Miquel four circle cross ratio product identity: **Theorem 16** (`miquel_four_circle_cross_ratio_product_identity`):
-- statement:
--   **Theorem 16** (`miquel_four_circle_cross_ratio_product_identity`):
--       Exact algebraic core of Miquel's Four-Circle Theorem over `Z[i]`:
--       for any eight complex points `A₁..A₄, B₁..B₄`,
--       (i) the four mixed-edge products cancel identically:
--           `(A₁-B₁)*(B₂-A₂)*(A₃-B₃)*(B₄-A₄) = (A₂-B₂)*(B₃-A₃)*(A₄-B₄)*(B₁-A₁)`;
--       (ii) consequently the cleared alternating product of the four circle cross-ratios equals
--            the product of the `A`-quadruple and `B`-quadruple cross-ratios, certifying that if
--            the four Miquel circles hold and `A₁..A₄` are concyclic then `B₁..B₄` are concyclic.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.miquel_four_circle_cross_ratio_product_identity` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L602-L692

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.miquel_four_circle_cross_ratio_product_identity
    (A1 A2 A3 A4 B1 B2 B3 B4 : Int × Int) :
    let e1 := csub A1 B1; let e2 := csub B2 A2; let e3 := csub A3 B3; let e4 := csub B4 A4;
    let f1 := csub A2 B2; let f2 := csub B3 A3; let f3 := csub A4 B4; let f4 := csub B1 A1;
    let N1 := cmul e1 e2; let D1 := cmul (csub A1 A2) (csub B2 B1);
    let N2 := cmul f1 f2; let D2 := cmul (csub A2 A3) (csub B3 B2);
    let N3 := cmul e3 e4; let D3 := cmul (csub A3 A4) (csub B4 B3);
    let N4 := cmul f3 f4; let D4 := cmul (csub A4 A1) (csub B1 B4);
    let crAn := cmul (csub A1 A4) (csub A2 A3); let crAd := cmul (csub A1 A2) (csub A3 A4);
    let crBn := cmul (csub B1 B4) (csub B2 B3); let crBd := cmul (csub B1 B2) (csub B3 B4);
    cmul (cmul e1 e2) (cmul e3 e4) = cmul (cmul f1 f2) (cmul f3 f4) ∧
    cmul (cmul (cmul N1 N3) (cmul D2 D4)) (cmul crAd crBd)
      = cmul (cmul (cmul D1 D3) (cmul N2 N4)) (cmul crAn crBn) := by sorry
