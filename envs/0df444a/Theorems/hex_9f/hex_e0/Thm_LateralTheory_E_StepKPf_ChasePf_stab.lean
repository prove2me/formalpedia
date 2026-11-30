-- Prove2me | Theorems.hex_9f.hex_e0.Thm_LateralTheory_E_StepKPf_ChasePf_stab
-- name    : LateralTheory.E.StepKPf.ChasePf.stab
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:01:24.977247+00:00
-- url     : https://prove2.me/theorems/9fe09086-bacb-5141-a06f-c8a363a9c411
-- title:
--   Chase Pf: stab
-- statement:
--   The Chase Pf construction uses the stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction/StepKOf.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction/StepKOf.lean#L35-L42

import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
open LateralTheory LateralTheory.E LateralTheory.E.StepKPf LateralTheory.E.StepKPf.ChasePf
variable {J : Type} [SmallCategory J]

theorem LateralTheory.E.StepKPf.ChasePf.stab {q : ℕ} (D : J ⥤ Scheme.{0}) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U : X.Opens) {n i : ℤ}
    {k l l' : J} (f : k ⟶ j0) (y : Ht q (sch.obj (D.obj k)) n i) (a : l ⟶ k) (m : l' ⟶ l) (g : l' ⟶ k) (hg : g = m ≫ a)
    (h : pull _ (sch.map (lv D e U (a ≫ f)).ι) _ _ (pull _ (sch.map (D.map a)) _ _ y) = 0) :
    pull _ (sch.map (lv D e U (g ≫ f)).ι) _ _ (pull _ (sch.map (D.map g)) _ _ y) = 0 := by sorry
