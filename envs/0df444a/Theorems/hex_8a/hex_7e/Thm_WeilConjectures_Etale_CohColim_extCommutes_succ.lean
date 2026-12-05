-- Prove2me | Theorems.hex_8a.hex_7e.Thm_WeilConjectures_Etale_CohColim_extCommutes_succ
-- name    : WeilConjectures.Etale.CohColim.extCommutes_succ
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:05:06.538841+00:00
-- url     : https://prove2.me/theorems/8a7e6b30-e28d-55ea-bcda-42182b4760fe
-- title:
--   Inductive step for Ext commuting with filtered colimits
-- statement:
--   If $\operatorname{Ext}^q(A,-)$ commutes with colimits of shape $K$ and $\operatorname{Ext}^{q+1}(A,\varinjlim I)=0$ for diagrams of injectives, then $\operatorname{Ext}^{q+1}(A,-)$ commutes with colimits of shape $K$.
-- source:
--   Stacks Project, Tag 03Q5; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a5.hex_34.Def_WeilConjectures_Etale_ExtFilteredColimits

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.CohColim
open CategoryTheory CategoryTheory.Limits Abelian
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe w v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {K : Type u'} [Category.{v'} K]
variable [EnoughInjectives C] [IsFiltered K] [HasColimitsOfShape K C]
  [HasExactColimitsOfShape K C] [∀ (D : K ⥤ C) (j : K), HasProduct (injFam D j)]
variable (A : C)

theorem WeilConjectures.Etale.CohColim.extCommutes_succ (q : ℕ)
    (ih : ∀ D : K ⥤ C, ExtCommutes A D (colimit.cocone D) q)
    (hac : ∀ I : K ⥤ C, (∀ k, Injective (I.obj k)) → Subsingleton (Ext A (colimit I) (q + 1)))
    (D : K ⥤ C) : ExtCommutes A D (colimit.cocone D) (q + 1) := by sorry
