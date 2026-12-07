-- Prove2me | Theorems.hex_96.hex_f7.Thm_WeilConjectures_Homological_derivedHomology_compIso
-- name    : WeilConjectures.Homological.derivedHomology_compIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:33.0417+00:00
-- url     : https://prove2.me/theorems/96f79aa4-9d45-5033-919c-894a6829a6c0
-- title:
--   Cohomology of the composition isomorphism of derived exact functors
-- statement:
--   For exact $F$, $G$ and $M\in D(A)$: $H^i$ of $D(GF)\cong D(G)D(F)$ followed by `dHN (F ⋙ G) i` equals `dHN G i` at $D(F)M$ followed by $G$ of `dHN F i`.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedCompIso)
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

theorem WeilConjectures.Homological.derivedHomology_compIso (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : ℤ) (M : DerivedCategory A) :
    (DerivedCategory.homologyFunctor C i).map ((derivedCompIso F G).hom.app M) ≫
        (dHN (F ⋙ G) i).hom.app M =
      (dHN G i).hom.app (F.mapDerivedCategory.obj M) ≫ G.map ((dHN F i).hom.app M) := by sorry
