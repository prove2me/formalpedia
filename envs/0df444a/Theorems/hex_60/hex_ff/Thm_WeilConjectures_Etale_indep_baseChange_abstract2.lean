-- Prove2me | Theorems.hex_60.hex_ff.Thm_WeilConjectures_Etale_indep_baseChange_abstract2
-- name    : WeilConjectures.Etale.indep_baseChange_abstract2
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:45.380185+00:00
-- url     : https://prove2.me/theorems/60ffa7a4-7566-517a-95ec-0921220ff357
-- title:
--   Abstract pasting lemma for the base change of change-of-model isomorphisms
-- statement:
--   In a categorical setting with functors $V$, $v_{X}$ and base change maps $\beta_j$, $\beta_k$, $\beta_a$, if two isomorphisms $a$, $c$ commute with the base change maps, then so does the composite change-of-model isomorphism $I=a^{-1}c$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

theorem WeilConjectures.Etale.indep_baseChange_abstract2 {D C₀ C₀' C C' : Type*} [Category* D] [Category* C₀]
    [Category* C₀'] [Category* C] [Category* C'] (E : D ⥤ C₀) (vXf : C₀ ⥤ C₀') (V : C ⥤ C')
    {Aj Ak Aa : C₀ ⥤ C} {Aj' Ak' Aa' : C₀' ⥤ C'}
    (I : E ⋙ Aj ≅ E ⋙ Ak) (I' : (E ⋙ vXf) ⋙ Aj' ≅ (E ⋙ vXf) ⋙ Ak')
    (a : E ⋙ Aa ≅ E ⋙ Aj) (c : E ⋙ Aa ≅ E ⋙ Ak)
    (a' : (E ⋙ vXf) ⋙ Aa' ≅ (E ⋙ vXf) ⋙ Aj') (c' : (E ⋙ vXf) ⋙ Aa' ≅ (E ⋙ vXf) ⋙ Ak')
    (hI : I = a.symm ≪≫ c) (hI' : I' = a'.symm ≪≫ c') (x : D)
    (βj : Aj ⋙ V ⟶ vXf ⋙ Aj') (βk : Ak ⋙ V ⟶ vXf ⋙ Ak') (βa : Aa ⋙ V ⟶ vXf ⋙ Aa')
    (ga : V.map (a.hom.app x) ≫ βj.app (E.obj x) = βa.app (E.obj x) ≫ a'.hom.app x)
    (gc : V.map (c.hom.app x) ≫ βk.app (E.obj x) = βa.app (E.obj x) ≫ c'.hom.app x) :
    V.map (I.hom.app x) ≫ βk.app (E.obj x) = βj.app (E.obj x) ≫ I'.hom.app x := by sorry
