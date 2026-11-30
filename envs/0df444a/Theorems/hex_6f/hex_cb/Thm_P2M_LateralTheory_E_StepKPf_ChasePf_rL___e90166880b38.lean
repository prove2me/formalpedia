-- Prove2me | Theorems.hex_6f.hex_cb.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38
-- name    : P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:01:26.049397+00:00
-- url     : https://prove2.me/theorems/6fcb78f9-e7a0-5fbc-8b3b-7071f4b67540
-- title:
--   P2 M Lateral Theory E Step KPf Chase Pf r L   e90166880b38: P2 M Lateral Theory E Step KPf Chase Pf r L   e90166880b38
-- statement:
--   The P2 M Lateral Theory E Step KPf Chase Pf r L   e90166880b38 construction uses the P2 M Lateral Theory E Step KPf Chase Pf r L   e90166880b38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction/StepKOf.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction/StepKOf.lean#L17-L19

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

theorem P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38 {D : J ⥤ Scheme.{0}} (c : Cone D) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U : X.Opens) {k : J}
    (f : k ⟶ j0) : rL c e U f ≫ (lv D e U f).ι = (lm c e U).ι ≫ c.π.app k := by sorry

alias «LateralTheory».«E».«StepKPf».«ChasePf».«rL_ι» := P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38
