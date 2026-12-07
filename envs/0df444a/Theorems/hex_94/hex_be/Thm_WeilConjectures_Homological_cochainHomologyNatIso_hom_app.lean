-- Prove2me | Theorems.hex_94.hex_be.Thm_WeilConjectures_Homological_cochainHomologyNatIso_hom_app
-- name    : WeilConjectures.Homological.cochainHomologyNatIso_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:49.092944+00:00
-- url     : https://prove2.me/theorems/94bea9d7-59a3-5a0e-8cb0-32d1ab33893c
-- title:
--   The identification $H^i(FK)\cong F(H^iK)$ is the homology comparison of short complexes
-- statement:
--   For exact $F$, the component of `cHN F i` at $K$ is the comparison of homology for the short complex of $K$ in degree $i$ (`mapHomologyIso`).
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
variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
local notation "cHN" => WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso

theorem WeilConjectures.Homological.cochainHomologyNatIso_hom_app (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (i : ℤ) (K : CochainComplex C ℤ) :
    (cHN F i).hom.app K = ((K.sc i).mapHomologyIso F).hom := by sorry
