-- Prove2me | Theorems.hex_c3.hex_2c.Thm_WeilConjectures_Homological_exactPlusSingle_homology
-- name    : WeilConjectures.Homological.exactPlusSingle_homology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:55.017128+00:00
-- url     : https://prove2.me/theorems/c32cdc8e-9ba9-5707-aaa7-9e2e51d774cb
-- title:
--   The identifications $H^nF^+\cong FH^n$ and $H^nS_n\cong\mathrm{id}$ are compatible
-- statement:
--   For exact $\varphi$, $n$ and $M$: $H^n$ of $\varphi^+(M[-n])\cong(\varphi M)[-n]$ followed by $H^n((\varphi M)[-n])\cong\varphi M$ equals $H^n\varphi^+\cong\varphi H^n$ at $M[-n]$ followed by $\varphi(H^n(M[-n])\cong M)$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso)
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

theorem WeilConjectures.Homological.exactPlusSingle_homology (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ]
    [PreservesFiniteColimits φ] (n : ℤ) (M : A) :
    (DerivedCategory.Plus.homologyFunctor B n).map ((exactPlusSingleNatIso φ n).hom.app M) ≫
        (sH n : _ ≅ 𝟭 B).hom.app (φ.obj M) =
      (exactPlusHomologyNatIso φ n).hom.app ((DerivedCategory.Plus.singleFunctor A n).obj M) ≫
        φ.map ((sH n : _ ≅ 𝟭 A).hom.app M) := by sorry
