-- Prove2me | Theorems.hex_71.hex_b8.Thm_WeilConjectures_Homological_singleMapHomologicalComplex_comp
-- name    : WeilConjectures.Homological.singleMapHomologicalComplex_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:36.829793+00:00
-- url     : https://prove2.me/theorems/71b869be-b556-59e4-9110-1c9b52726abd
-- title:
--   Single complexes and composition of functors on complexes
-- statement:
--   For additive $F$, $G$, $n$ and $X$, the identification $GF(X[-n])\cong(GFX)[-n]$ on complexes is $G$ of the one for $F$ followed by the one for $G$ at $FX$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]

theorem WeilConjectures.Homological.singleMapHomologicalComplex_comp (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] (n : ℤ)
    (X : A) :
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app
          ((HomologicalComplex.single A (.up ℤ) n).obj X) ≫
        (HomologicalComplex.singleMapHomologicalComplex (F ⋙ G) (.up ℤ) n).hom.app X =
      (G.mapHomologicalComplex (.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).hom.app X) ≫
        (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) n).hom.app (F.obj X) := by sorry
