-- Prove2me | Theorems.hex_ad.hex_28.Thm_WeilConjectures_TraceFormula_ModEll_finGood_single
-- name    : WeilConjectures.TraceFormula.ModEll.finGood_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:44:13.385321+00:00
-- url     : https://prove2.me/theorems/ad28de9a-31c5-5e1e-99a7-2311093a3460
-- title:
--   A sheaf with finite étale cohomology gives FinGood complexes in every degree
-- statement:
--   Let $X$ be a scheme and $A$ an abelian sheaf on the small étale site of $X$ such that $H^m(X,A)$ is finite for every $m\ge 0$. Then for every $n\in\mathbb Z$ the complex $A[-n]$ ($A$ placed in degree $n$) is `FinGood` with respect to $\mathbb Z$: $\operatorname{Hom}_{D(X)}(\mathbb Z,A[-n][k])$ is finite for every $k\in\mathbb Z$.
-- source:
--   The Stacks Project, Derived Categories, Section 13.27 (Tag 06XP). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood
import Definitions.hex_36.hex_2b.Def_WeilConjectures_TraceFormula_CorollaryModEllLeray
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange
import Definitions.hex_47.hex_16.Def_WeilConjectures_TraceFormula_ProjDevissageGE
import Definitions.hex_5a.hex_ac.Def_WeilConjectures_TraceFormula_ProjResGlue

set_option autoImplicit false
open WeilConjectures.TraceFormula.ModEll
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.TraceFormula.ModEll.finGood_single {X : Scheme.{0}} {A : SmallEtaleAbelianSheaf X} (hA : ∀ m : ℕ, Finite (A.H m)) (n : ℤ) :
    FinGood (VT (topEtale X)) ((singleFunctor _ n).obj A) := by sorry
