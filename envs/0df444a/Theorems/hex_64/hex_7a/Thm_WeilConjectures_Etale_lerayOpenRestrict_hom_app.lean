-- Prove2me | Theorems.hex_64.hex_7a.Thm_WeilConjectures_Etale_lerayOpenRestrict_hom_app
-- name    : WeilConjectures.Etale.lerayOpenRestrict_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:27:06.78958+00:00
-- url     : https://prove2.me/theorems/647a096c-c132-5101-b538-eb022f74331e
-- title:
--   Components of the derived open restriction
-- statement:
--   For a cartesian square $(j_P,r,g,j_V)$ with open immersions and an open $j$, the derived open restriction at $M$ is the derived open base change isomorphism at $(jj_P)_!M$ followed by $Rr_*$ of $j_P^*$ of $(jj_P)_!\cong j_{P!}j_!$ and the inverse unit of $j_{P!}\dashv j_P^*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6, pp. 215–216; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.70.4 (tag 0F70), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_00.Def_WeilConjectures_Etale_LerayOpenRestrictIdNormalizeDefs

attribute [local instance] WeilConjectures.Etale.sq1eShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushOpenBaseChangeNatIso openShriekUnitNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp
local notation "lOR" => WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict

theorem WeilConjectures.Etale.lerayOpenRestrict_hom_app {U P X V Y : Scheme.{0}}
    (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (lOR jP r g jV H j).hom.app M =
      (derivedPushOpenBaseChangeNatIso jP r g jV H).hom.app ((pullPlus (shriek (j ≫ jP))).obj M) ≫
        (derivedPush r).map ((pullPlus (restr jP)).map ((pPSC j jP).hom.app M)) ≫
        (derivedPush r).map ((openShriekUnitNatIso jP).inv.app ((pullPlus (shriek j)).obj M)) := by sorry
