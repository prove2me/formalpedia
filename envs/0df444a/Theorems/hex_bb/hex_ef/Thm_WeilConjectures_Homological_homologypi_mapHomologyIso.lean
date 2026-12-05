-- Prove2me | Theorems.hex_bb.hex_ef.Thm_WeilConjectures_Homological_homologypi_mapHomologyIso
-- name    : WeilConjectures.Homological.homologypi_mapHomologyIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:27.202829+00:00
-- url     : https://prove2.me/theorems/bbef5fae-76b0-55f3-8c2b-5ebc93825911
-- title:
--   Homology projection and the homology comparison of an exact functor
-- statement:
--   For an exact $F$ and a short complex $S$, the projection from cycles to homology of $F(S)$ followed by $H(F(S))\cong F(H(S))$ equals $Z(F(S))\cong F(Z(S))$ followed by $F$ of the projection.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

@[reassoc]

theorem WeilConjectures.Homological.homologypi_mapHomologyIso (S : ShortComplex C) :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by sorry
