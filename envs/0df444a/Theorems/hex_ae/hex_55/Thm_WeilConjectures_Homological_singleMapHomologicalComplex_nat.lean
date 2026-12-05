-- Prove2me | Theorems.hex_ae.hex_55.Thm_WeilConjectures_Homological_singleMapHomologicalComplex_nat
-- name    : WeilConjectures.Homological.singleMapHomologicalComplex_nat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:37.75587+00:00
-- url     : https://prove2.me/theorems/ae552bc2-7256-5324-a0e2-d0bc3ee6695a
-- title:
--   Single complexes and natural transformations on complexes
-- statement:
--   For $\tau:F\to G$ additive, $n$ and $X$, $\tau$ applied termwise to $X[-n]$ followed by $G(X[-n])\cong(GX)[-n]$ equals $F(X[-n])\cong(FX)[-n]$ followed by $\tau_X[-n]$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]

theorem WeilConjectures.Homological.singleMapHomologicalComplex_nat {F G : A ⥤ B} [F.Additive] [G.Additive] (τ : F ⟶ G) (n : ℤ)
    (X : A) :
    (NatTrans.mapHomologicalComplex τ (.up ℤ)).app ((HomologicalComplex.single A (.up ℤ) n).obj X) ≫
        (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) n).hom.app X =
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).hom.app X ≫
        (HomologicalComplex.single B (.up ℤ) n).map (τ.app X) := by sorry
