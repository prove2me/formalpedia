-- Prove2me | Theorems.hex_ae.hex_19.Thm_WeilConjectures_Homological_mateEquiv_cube_app
-- name    : WeilConjectures.Homological.mateEquiv_cube_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:25.643165+00:00
-- url     : https://prove2.me/theorems/ae19cd3c-278b-55a6-b5b1-9d8691d97967
-- title:
--   Mates and pastings of the faces of a cube, componentwise
-- statement:
--   Componentwise form of `mateEquiv_cube` at an object $M$.
--   A *two-square* (`TwoSquare T L R B`) is a natural transformation $T\circ R\to L\circ B$; `hComp`/`vComp` paste two-squares, and `whiskerLeft`/`whiskerRight`/`whiskerTop`/`whiskerBottom` compose them with natural transformations.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(ii), pp. 119–121 (compatibility of base change maps with composition, diagram (3.7.2.2)); J. Ayoub, Les six opérations de Grothendieck et le formalisme des cycles évanescents dans le monde motivique (Astérisque 314–315, SMF, 2007), author's version of the thesis, pages of that version, Proposition 1.1.11 (compatibility of mates with vertical composition), pp. 10–11; J. Ayoub, Les six opérations de Grothendieck et le formalisme des cycles évanescents dans le monde motivique (Astérisque 314–315, SMF, 2007), author's version of the thesis, pages of that version, Proposition 1.1.12 (compatibility of mates with horizontal composition), pp. 11–12; E. Cheng, N. Gurski, E. Riehl, Multivariable adjunctions and mates, arXiv:1208.4520v2, Theorem 1.2 (Kelly–Street: taking mates is an isomorphism of double categories), p. 7. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory
open TwoSquare
variable {CY CV CX CP CY' CV' CX' CP' : Type*} [Category* CY] [Category* CV] [Category* CX]
  [Category* CP] [Category* CY'] [Category* CV'] [Category* CX'] [Category* CP']
  {ρV : CY ⥤ CV} {RjV : CV ⥤ CY} {ρP : CX ⥤ CP} {RjP : CP ⥤ CX}
  {ρV' : CY' ⥤ CV'} {RjV' : CV' ⥤ CY'} {ρP' : CX' ⥤ CP'} {RjP' : CP' ⥤ CX'}
  {Lv : CY ⥤ CY'} {Rv : CY' ⥤ CY} {LvV : CV ⥤ CV'} {RvV : CV' ⥤ CV}
  {LvX : CX ⥤ CX'} {RvX : CX' ⥤ CX} {LvP : CP ⥤ CP'} {RvP : CP' ⥤ CP}
  {Gg : CX ⥤ CY} {Hr : CP ⥤ CV} {Gg' : CX' ⥤ CY'} {Hr' : CP' ⥤ CV'}
  (aV : ρV ⊣ RjV) (aP : ρP ⊣ RjP) (aV' : ρV' ⊣ RjV') (aP' : ρP' ⊣ RjP')
  (bv : Lv ⊣ Rv) (bV : LvV ⊣ RvV) (bX : LvX ⊣ RvX) (bP : LvP ⊣ RvP)

theorem WeilConjectures.Homological.mateEquiv_cube_app (eH : TwoSquare RjP Hr Gg RjV) (eH' : TwoSquare RjP' Hr' Gg' RjV')
    (eG : TwoSquare RvX Gg' Gg Rv) (eR : TwoSquare RvP Hr' Hr RvV)
    (cV : RjV' ⋙ Rv ⟶ RvV ⋙ RjV) (cP : RjP' ⋙ RvX ⟶ RvP ⋙ RjP)
    (κV : ρV ⋙ LvV ⟶ Lv ⋙ ρV') (κP : ρP ⋙ LvP ⟶ LvX ⋙ ρP')
    (hκV : conjugateEquiv (bv.comp aV') (aV.comp bV) κV = cV)
    (hκP : conjugateEquiv (bX.comp aP') (aP.comp bP) κP = cP)
    (h : (eH' ≫ₕ eG).whiskerBottom cV = (eR ≫ₕ eH).whiskerTop cP) (M : CX) :
    κV.app (Gg.obj M) ≫ ρV'.map (((mateEquiv bX bv).symm eG).app M) ≫
        ((mateEquiv aP' aV').symm eH').app (LvX.obj M) =
      LvV.map (((mateEquiv aP aV).symm eH).app M) ≫
        ((mateEquiv bP bV).symm eR).app (ρP.obj M) ≫ Hr'.map (κP.app M) := by sorry
