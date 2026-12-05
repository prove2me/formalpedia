-- Prove2me | Theorems.hex_ac.hex_1d.Thm_WeilConjectures_Etale_CohColim_ExtCommutes_bijective_colimit_post
-- name    : WeilConjectures.Etale.CohColim.ExtCommutes.bijective_colimit_post
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:22.275658+00:00
-- url     : https://prove2.me/theorems/ac1dc8fa-fd9e-5cd5-8935-c2a645a044b7
-- title:
--   Ext commuting with a filtered colimit gives a bijective comparison map
-- statement:
--   Let $\mathcal C$ be an abelian category with Ext groups in universe $w$, $A\in\mathcal C$, $q\in\mathbb N$, and $D:K\to\mathcal C$ a diagram over a filtered category $K$ with a colimit, such that the composite $K\to\mathcal C\xrightarrow{\operatorname{Ext}^q(A,-)}\mathrm{Ab}$ has a colimit and the forgetful functor $\mathrm{Ab}\to\mathrm{Set}$ preserves colimits of shape $K$. If $\operatorname{Ext}^q(A,-)$ commutes with the colimit cocone of $D$ in the elementwise sense of `ExtCommutes` (every class on the colimit comes from some $D(k)$, and a class on $D(k)$ that dies on the colimit already dies on some $D(m)$), then the canonical map
--   $$\operatorname{colim}_k\operatorname{Ext}^q(A,D(k))\longrightarrow\operatorname{Ext}^q(A,\operatorname{colim}_kD(k))$$
--   is bijective.
-- source:
--   Elementwise description of filtered colimits of abelian groups; auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

theorem WeilConjectures.Etale.CohColim.ExtCommutes.bijective_colimit_post [IsFiltered K] {A : C} {D : K ⥤ C} {q : ℕ}
    [HasColimit D] [HasColimit (D ⋙ extFunctorObj.{w} A q)]
    [PreservesColimitsOfShape K (forget AddCommGrpCat.{w})]
    (h : ExtCommutes A D (colimit.cocone D) q) :
    Function.Bijective (colimit.post D (extFunctorObj.{w} A q)) := by sorry
