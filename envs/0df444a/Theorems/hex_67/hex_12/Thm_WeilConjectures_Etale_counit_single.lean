-- Prove2me | Theorems.hex_67.hex_12.Thm_WeilConjectures_Etale_counit_single
-- name    : WeilConjectures.Etale.counit_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:43.312429+00:00
-- url     : https://prove2.me/theorems/6712c350-8e03-5e95-aa9b-aac455a577f8
-- title:
--   The counit of the derived adjunction of exact functors on objects in a single degree
-- statement:
--   Let $L\dashv R$ be an adjunction between exact functors of abelian categories, $n\in\mathbb Z$ and $Z$ an object. The counit of the induced derived adjunction at $Z[n]$ is $L(R(Z[n]))\cong L(R(Z)[n])\cong(LR(Z))[n]$ followed by the counit of $L\dashv R$ placed in degree $n$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (the derived functor of an exact functor is computed termwise); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5), p. 90 (conjugate transformations of adjoint functors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.counit_single (a : L ⊣ R) (n : ℤ) (Z : B) :
    (exactDerivedAdjunction a).counit.app ((DerivedCategory.singleFunctor B n).obj Z) =
      L.mapDerivedCategory.map ((R.mapDerivedCategorySingleFunctor n).hom.app Z) ≫
        (L.mapDerivedCategorySingleFunctor n).hom.app (R.obj Z) ≫
        (DerivedCategory.singleFunctor B n).map (a.counit.app Z) := by sorry
