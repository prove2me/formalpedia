-- Prove2me | Theorems.hex_a2.hex_d2.Thm_WeilConjectures_Homological_exactDerivedAdjunction_counit_Q
-- name    : WeilConjectures.Homological.exactDerivedAdjunction_counit_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:46.978402+00:00
-- url     : https://prove2.me/theorems/a2d24ffb-aac3-54ef-a9d7-6118545bf76a
-- title:
--   The counit of the derived adjunction of exact functors on the image of a complex
-- statement:
--   For $a:L\dashv R$ between exact functors and a complex $K$, the counit of $D(L)\dashv D(R)$ at the image of $K$ is the factorization isomorphisms followed by the image of the termwise counit.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)
open private WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction from Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

theorem WeilConjectures.Homological.exactDerivedAdjunction_counit_Q (a : L ⊣ R) (K : CochainComplex B ℤ) :
    (exactDerivedAdjunction a).counit.app (DerivedCategory.Q.obj K) =
      L.mapDerivedCategory.map (R.mapDerivedCategoryFactors.hom.app K) ≫
        L.mapDerivedCategoryFactors.hom.app ((R.mapHomologicalComplex _).obj K) ≫
        DerivedCategory.Q.map ((WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction a).counit.app K) := by sorry
