-- Prove2me | Theorems.hex_4e.hex_d0.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_homology_single_deg
-- name    : WeilConjectures.Etale.lerayLevelDiagram_comp_homology_single_deg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:24:56.667641+00:00
-- url     : https://prove2.me/theorems/4ed0bffa-c341-5a60-9d84-53df897b0b75
-- title:
--   Leray level diagrams are stable under taking a cohomology sheaf placed in any degree
-- statement:
--   If $E$ is a Leray level diagram in $D^+$ of abelian étale sheaves on $X$, then so is $x\mapsto H^m(E_x)[-a]$ for all $m,a\in\mathbb Z$.
--   A *Leray level diagram* (`LerayLevelDiagram E`) is a diagram $E$ in $D^+$ of abelian étale sheaves on $X$ each of whose values is isomorphic to the image, under the forgetful functor, of a complex of sheaves of $\mathbb Z/n$-modules for some $n\ne0$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open WeilConjectures.CurveTrace.CoefficientComplex WeilConjectures.CurveTrace.CoefficientComplex.Coefficients
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.lerayLevelDiagram_comp_homology_single_deg {X : Scheme.{0}} {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) (m a : ℤ) :
    LerayLevelDiagram (E ⋙ DerivedCategory.Plus.homologyFunctor _ m ⋙
      DerivedCategory.Plus.singleFunctor _ a) := by sorry
