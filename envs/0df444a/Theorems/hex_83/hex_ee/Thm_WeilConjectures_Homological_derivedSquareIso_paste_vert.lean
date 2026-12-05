-- Prove2me | Theorems.hex_83.hex_ee.Thm_WeilConjectures_Homological_derivedSquareIso_paste_vert
-- name    : WeilConjectures.Homological.derivedSquareIso_paste_vert
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:28:31.28076+00:00
-- url     : https://prove2.me/theorems/83ee5e0f-795b-5903-8459-5ddb35b2fa5d
-- title:
--   Derived squares of exact functors are compatible with vertical pasting
-- statement:
--   For exact functors forming two squares $\sigma_J:Jp\cong uJ'$, $\sigma_K:Kx\cong pK'$ and composites $JK$, $J'K'$ with identifications $c$, $c'$, if $\sigma_{JK}$ is the pasting of $\sigma_J$ and $\sigma_K$ through $c$, $c'$, then `derivedSquareIso σJK` is the pasting of the derived squares through $D(c)$, $D(c')$ and the composition isomorphisms.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Homological
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)
variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C] [Category* A']
  [Category* B'] [Category* C'] [Abelian A] [Abelian B] [Abelian C] [Abelian A'] [Abelian B']
  [Abelian C'] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [HasDerivedCategory A'] [HasDerivedCategory B'] [HasDerivedCategory C']
  {J : A ⥤ B} {K : B ⥤ C} {JK : A ⥤ C} {J' : A' ⥤ B'} {K' : B' ⥤ C'} {JK' : A' ⥤ C'}
  {u : A ⥤ A'} {p : B ⥤ B'} {x : C ⥤ C'}
  [J.Additive] [K.Additive] [JK.Additive] [J'.Additive] [K'.Additive] [JK'.Additive]
  [u.Additive] [p.Additive] [x.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J] [PreservesFiniteLimits K]
  [PreservesFiniteColimits K] [PreservesFiniteLimits JK] [PreservesFiniteColimits JK]
  [PreservesFiniteLimits J'] [PreservesFiniteColimits J'] [PreservesFiniteLimits K']
  [PreservesFiniteColimits K'] [PreservesFiniteLimits JK'] [PreservesFiniteColimits JK']
  [PreservesFiniteLimits u] [PreservesFiniteColimits u] [PreservesFiniteLimits p]
  [PreservesFiniteColimits p] [PreservesFiniteLimits x] [PreservesFiniteColimits x]

theorem WeilConjectures.Homological.derivedSquareIso_paste_vert (c : JK ≅ J ⋙ K) (c' : JK' ≅ J' ⋙ K')
    (σJ : J ⋙ p ≅ u ⋙ J') (σK : K ⋙ x ≅ p ⋙ K') (σJK : JK ⋙ x ≅ u ⋙ JK')
    (hS : σJK.hom = Functor.whiskerRight c.hom x ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft J σK.hom ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight σJ.hom K' ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft u c'.inv) (M : DerivedCategory A) :
    (derivedSquareIso σJK).hom.app M =
      x.mapDerivedCategory.map ((derivedNatIso c).hom.app M ≫ (derivedCompIso J K).inv.app M) ≫
        (derivedSquareIso σK).hom.app (J.mapDerivedCategory.obj M) ≫
        K'.mapDerivedCategory.map ((derivedSquareIso σJ).hom.app M) ≫
        (derivedCompIso J' K').hom.app (u.mapDerivedCategory.obj M) ≫
        (derivedNatIso c').inv.app (u.mapDerivedCategory.obj M) := by sorry
