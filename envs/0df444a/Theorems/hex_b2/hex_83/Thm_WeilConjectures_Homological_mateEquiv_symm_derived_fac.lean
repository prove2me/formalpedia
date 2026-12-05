-- Prove2me | Theorems.hex_b2.hex_83.Thm_WeilConjectures_Homological_mateEquiv_symm_derived_fac
-- name    : WeilConjectures.Homological.mateEquiv_symm_derived_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:27.669455+00:00
-- url     : https://prove2.me/theorems/b283aad6-280b-5b64-a159-bd231a0e498f
-- title:
--   Mates commute with passing to derived functors
-- statement:
--   Given adjunctions on homotopy categories and on derived categories compatible through the localizations (units and counits matching the derived units), the mate of the derived exchange, read after the derived unit of $f$, equals the image of the mate of the exchange on homotopy categories followed by the derived unit of $f'$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry
variable {HY HY' HX HX' DY DY' DX DX' : Type*}
  [Category* HY] [Category* HY'] [Category* HX] [Category* HX']
  [Category* DY] [Category* DY'] [Category* DX] [Category* DX']
  {QY : HY ⥤ DY} {QY' : HY' ⥤ DY'} {QX : HX ⥤ DX} {QX' : HX' ⥤ DX'}
  {f : HY ⥤ HX} {f' : HY' ⥤ HX'} {gs : HX ⥤ HX'} {g : HX' ⥤ HX} {gs' : HY ⥤ HY'} {g' : HY' ⥤ HY}
  {Rf : DY ⥤ DX} {Rf' : DY' ⥤ DX'} {Lg : DX ⥤ DX'} {Rg : DX' ⥤ DX} {Lg' : DY ⥤ DY'}
  {Rg' : DY' ⥤ DY}
  (a' : gs' ⊣ g') (a : gs ⊣ g) (A' : Lg' ⊣ Rg') (A : Lg ⊣ Rg)
  (e : g' ⋙ f ⟶ f' ⋙ g) (E : Rg' ⋙ Rf ⟶ Rf' ⋙ Rg)
  (uf : f ⋙ QX ⟶ QY ⋙ Rf) (uf' : f' ⋙ QX' ⟶ QY' ⋙ Rf')
  (ug : g ⋙ QX ⟶ QX' ⋙ Rg) (ug' : g' ⋙ QY ⟶ QY' ⋙ Rg')
  (p : QX ⋙ Lg ≅ gs ⋙ QX') (p' : QY ⋙ Lg' ≅ gs' ⋙ QY')

theorem WeilConjectures.Homological.mateEquiv_symm_derived_fac
    (hη : ∀ K : HY, A'.unit.app (QY.obj K) ≫ Rg'.map (p'.hom.app K) =
      QY.map (a'.unit.app K) ≫ ug'.app (gs'.obj K))
    (hε : ∀ M : HX', Lg.map (ug.app M) ≫ A.counit.app (QX'.obj M) =
      p.hom.app (g.obj M) ≫ QX'.map (a.counit.app M))
    (hE : ∀ N : HY', uf.app (g'.obj N) ≫ Rf.map (ug'.app N) ≫ E.app (QY'.obj N) =
      QX.map (e.app N) ≫ ug.app (f'.obj N) ≫ Rg.map (uf'.app N))
    (K : HY) :
    Lg.map (uf.app K) ≫ ((mateEquiv A' A).symm E).app (QY.obj K) =
      p.hom.app (f.obj K) ≫ QX'.map (((mateEquiv a' a).symm e).app K) ≫
        uf'.app (gs'.obj K) ≫ Rf'.map (p'.inv.app K) := by sorry
