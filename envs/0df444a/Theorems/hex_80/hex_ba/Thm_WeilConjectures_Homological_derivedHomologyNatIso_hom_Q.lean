-- Prove2me | Theorems.hex_80.hex_ba.Thm_WeilConjectures_Homological_derivedHomologyNatIso_hom_Q
-- name    : WeilConjectures.Homological.derivedHomologyNatIso_hom_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:49.086871+00:00
-- url     : https://prove2.me/theorems/80ba4127-3123-5fad-be41-7572b4115f3f
-- title:
--   The identification $H^iD(F)\cong FH^i$ on the image of a complex
-- statement:
--   For exact $F$, $i$ and a complex $P$, `dHN F i` at the image of $P$ is read through the factorizations of $H^i$ via complexes and `cHN F i`.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso
local notation "cHN" => WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso

theorem WeilConjectures.Homological.derivedHomologyNatIso_hom_Q (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (i : ℤ) (P : CochainComplex A ℤ) :
    (dHN F i).hom.app (DerivedCategory.Q.obj P) =
      (DerivedCategory.homologyFunctor B i).map (F.mapDerivedCategoryFactors.hom.app P) ≫
        (DerivedCategory.homologyFunctorFactors B i).hom.app ((F.mapHomologicalComplex _).obj P) ≫
        (cHN F i).hom.app P ≫ F.map ((DerivedCategory.homologyFunctorFactors A i).inv.app P) := by sorry
