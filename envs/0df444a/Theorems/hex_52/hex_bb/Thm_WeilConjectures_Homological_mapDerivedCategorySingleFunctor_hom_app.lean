-- Prove2me | Theorems.hex_52.hex_bb.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_hom_app
-- name    : WeilConjectures.Homological.mapDerivedCategorySingleFunctor_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:29.552852+00:00
-- url     : https://prove2.me/theorems/52bbecff-260d-5c11-8db7-a6c704e0b0dd
-- title:
--   Components of $D(F)(X[-n])\cong(FX)[-n]$
-- statement:
--   For exact $F$, $n$ and $X$, the identification $D(F)(X[-n])\cong(FX)[-n]$ is the factorization of $D(F)$ through complexes at the single complex $X[-n]$, followed by the image of $F(X[-n])\cong(FX)[-n]$ on complexes.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

theorem WeilConjectures.Homological.mapDerivedCategorySingleFunctor_hom_app (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (n : ℤ) (X : A) :
    (F.mapDerivedCategorySingleFunctor n).hom.app X =
      F.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single A (.up ℤ) n).obj X) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).hom.app X) := by sorry
