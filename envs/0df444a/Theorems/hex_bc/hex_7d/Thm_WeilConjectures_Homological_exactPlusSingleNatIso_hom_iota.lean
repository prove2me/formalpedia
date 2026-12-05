-- Prove2me | Theorems.hex_bc.hex_7d.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_iota
-- name    : WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:21:12.042509+00:00
-- url     : https://prove2.me/theorems/bc7d71ec-e4cc-4f7f-a895-99378d1117bb
-- title:
--   The single-complex identification on $D^+$ is the one on $D$
-- statement:
--   For exact $F$, $n$ and $X$, `exactPlusSingleNatIso F n` at $X$, viewed in $D$, is $D(F)(X[-n])\cong(FX)[-n]$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits

open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]

theorem WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (n : ℤ) (X : A) :
    DerivedCategory.Plus.ι.map ((exactPlusSingleNatIso F n).hom.app X) =
      (F.mapDerivedCategorySingleFunctor n).hom.app X := by sorry
