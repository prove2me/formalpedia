-- Prove2me | Theorems.hex_8c.hex_f3.Thm_WeilConjectures_Homological_mapHomologyIso_comp
-- name    : WeilConjectures.Homological.mapHomologyIso_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:31.313259+00:00
-- url     : https://prove2.me/theorems/8cf34808-8c35-5f6a-afdf-0ca17ae7dde8
-- title:
--   Homology comparison for a composite of exact functors on short complexes
-- statement:
--   For exact $F$, $G$ and a short complex $S$, the homology comparison for $GF$ is the comparison for $G$ at $F(S)$ followed by $G$ of the comparison for $F$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem WeilConjectures.Homological.mapHomologyIso_comp (S : ShortComplex C) :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by sorry
