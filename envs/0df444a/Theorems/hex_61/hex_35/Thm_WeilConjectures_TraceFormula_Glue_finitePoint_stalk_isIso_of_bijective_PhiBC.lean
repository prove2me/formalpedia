-- Prove2me | Theorems.hex_61.hex_35.Thm_WeilConjectures_TraceFormula_Glue_finitePoint_stalk_isIso_of_bijective_PhiBC
-- name    : WeilConjectures.TraceFormula.Glue.finitePoint_stalk_isIso_of_bijective_PhiBC
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:49:24.432154+00:00
-- url     : https://prove2.me/theorems/6135085f-e26f-5bfe-ab8f-0593eca6dd4f
-- title:
--   Base change on stalks from the fibre comparison
-- statement:
--   For a pullback square $H$ of $g:X\to Y$ (quasi-compact, quasi-separated) along $\pi:Y'\to Y$, a separably closed geometric point $s$ of $Y'$, $q$ and $G$ on $X$: if `PhiBC H s q G` is bijective then the base change map $\pi^*R^qg_*G\to R^qg'_*\pi'^*G$ is an isomorphism on the stalk at $s$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk ProLim CohPb
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Glue.finitePoint_stalk_isIso_of_bijective_PhiBC
    {X Y X' Y' : Scheme.{0}} {g : X ⟶ Y} {π : Y' ⟶ Y}
    {g' : X' ⟶ Y'} {π' : X' ⟶ X} (H : IsPullback π' g' g π)
    [QuasiCompact g] [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g']
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y')
    (q : ℕ) (G : SmallEtaleAbelianSheaf X)
    (hPhi : Function.Bijective (PhiBC H s q G)) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1}).map
      (higherDirectImageBaseChange H q G)) := by sorry
