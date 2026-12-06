-- Prove2me | Theorems.hex_63.hex_51.Thm_WeilConjectures_TraceFormula_ModEll_finite_H_of_finGood_push
-- name    : WeilConjectures.TraceFormula.ModEll.finite_H_of_finGood_push
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:44:15.424418+00:00
-- url     : https://prove2.me/theorems/63513038-0227-5703-8692-68a69e21120c
-- title:
--   Finiteness of étale cohomology from a FinGood pushforward of an injective resolution
-- statement:
--   Let $f:Y\to X$ be a morphism of schemes, $F$ an abelian sheaf on the small étale site of $Y$ and $R$ an injective resolution of $F$. If $f_*R$, viewed in $D(X)$, is `FinGood` with respect to $\mathbb Z$ (every $\operatorname{Hom}_{D(X)}(\mathbb Z,f_*R[k])$ finite), then $H^q(Y,F)$ is finite for every $q\ge 0$.
-- source:
--   The Stacks Project, Étale Cohomology, Proposition 59.54.2 (Tag 03QC); Derived Categories, Section 13.27 (Tag 06XP). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood
import Definitions.hex_36.hex_2b.Def_WeilConjectures_TraceFormula_CorollaryModEllLeray
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange

set_option autoImplicit false
open WeilConjectures.TraceFormula.ModEll
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.TraceFormula.ModEll.finite_H_of_finGood_push {X Y : Scheme.{0}} (f : Y ⟶ X) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
    (h : FinGood (VT (topEtale X)) (Q.obj ((cxPush f).obj R.cochainComplex))) (q : ℕ) :
    Finite (F.H q) := by sorry
