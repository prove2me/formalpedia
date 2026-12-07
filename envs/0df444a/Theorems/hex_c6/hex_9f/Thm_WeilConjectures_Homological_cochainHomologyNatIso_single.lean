-- Prove2me | Theorems.hex_c6.hex_9f.Thm_WeilConjectures_Homological_cochainHomologyNatIso_single
-- name    : WeilConjectures.Homological.cochainHomologyNatIso_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:52.99428+00:00
-- url     : https://prove2.me/theorems/c69fd57a-cddf-5693-9213-b591ff8300b0
-- title:
--   The identification $H^nF\cong FH^n$ on a single complex
-- statement:
--   For exact $F$, $n$ and $X$, `cHN F n` at $X[-n]$ followed by $F(H^n(X[-n])\cong X)$ equals $H^n$ of $F(X[-n])\cong(FX)[-n]$ followed by $H^n((FX)[-n])\cong FX$.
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
open private WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
local notation "cHN" => WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso

theorem WeilConjectures.Homological.cochainHomologyNatIso_single (n : ℤ) (X : C) :
    (cHN F n).hom.app ((HomologicalComplex.single C (.up ℤ) n).obj X) ≫
        F.map (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n X).hom =
      (HomologicalComplex.homologyFunctor D _ n).map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).hom.app X) ≫
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n (F.obj X)).hom := by sorry
