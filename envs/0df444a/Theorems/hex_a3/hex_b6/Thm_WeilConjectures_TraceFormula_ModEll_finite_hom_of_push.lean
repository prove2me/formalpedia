-- Prove2me | Theorems.hex_a3.hex_b6.Thm_WeilConjectures_TraceFormula_ModEll_finite_hom_of_push
-- name    : WeilConjectures.TraceFormula.ModEll.finite_hom_of_push
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:44:14.887474+00:00
-- url     : https://prove2.me/theorems/a3b6f3fc-c237-5ffc-8755-7bb2b1a15c16
-- title:
--   Finiteness of derived Hom from the constant sheaf descends along a pushforward
-- statement:
--   Let $f:Y\to X$ be a morphism of schemes and $I$ a bounded below complex of injective abelian sheaves on the small étale site of $Y$. If $\operatorname{Hom}_{D(X)}(\mathbb Z,f_*I)$ is finite, then $\operatorname{Hom}_{D(Y)}(\mathbb Z,I)$ is finite (here $\mathbb Z$ is the free sheaf on the terminal object, placed in degree $0$).
-- source:
--   The Stacks Project, Cohomology on Sites, Lemma 21.14.1 (Tag 072Z), and Étale Cohomology, Proposition 59.54.2 (Tag 03QC). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange
import Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray

set_option autoImplicit false
open WeilConjectures.TraceFormula.ModEll
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.TraceFormula.ModEll.finite_hom_of_push {X Y : Scheme.{0}} (f : Y ⟶ X) (I : CochainComplex (SmallEtaleAbelianSheaf Y) ℤ) (d : ℤ)
    [I.IsStrictlyGE d] [∀ n, Injective (I.X n)]
    (h : Finite (VT (topEtale X) ⟶ Q.obj ((cxPush f).obj I))) :
    Finite (VT (topEtale Y) ⟶ Q.obj I) := by sorry
