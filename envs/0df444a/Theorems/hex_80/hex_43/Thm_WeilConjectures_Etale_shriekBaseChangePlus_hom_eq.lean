-- Prove2me | Theorems.hex_80.hex_43.Thm_WeilConjectures_Etale_shriekBaseChangePlus_hom_eq
-- name    : WeilConjectures.Etale.shriekBaseChangePlus_hom_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:27:08.518813+00:00
-- url     : https://prove2.me/theorems/804326a6-1264-5736-9fab-7ffb09eb18c0
-- title:
--   The base change isomorphism of $j_!$ on $D^+$ is induced from sheaves
-- statement:
--   For a cartesian square $h:(u,j',j,i)$ with $j$, $j'$ open immersions, the base change isomorphism $i^*j_!\cong j'_!u^*$ on $D^+$ is the isomorphism induced (`plusSquareIso`) by the base change isomorphism on abelian sheaves (`shriekCartesianIso`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_25.Def_WeilConjectures_Etale_ShriekBaseChangePlusIdDefs

attribute [local instance] WeilConjectures.Etale.o3bc5gaShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

open WeilConjectures.Homological (plusSquareIso)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.shriekBaseChangePlus_hom_eq {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j]
    {i : P' ⟶ P} {u : U' ⟶ U} {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i) :
    (shriekBaseChangePlus h).hom = (plusSquareIso (shriekCartesianIso j i u j' h)).hom := by sorry
