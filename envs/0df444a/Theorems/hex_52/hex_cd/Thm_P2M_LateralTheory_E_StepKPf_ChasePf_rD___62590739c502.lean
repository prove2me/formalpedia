-- Prove2me | Theorems.hex_52.hex_cd.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
-- name    : P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:01:25.002581+00:00
-- url     : https://prove2.me/theorems/52cdeaaf-d3a5-54f3-a75b-c8dc0da3845f
-- title:
--   P2 M Lateral Theory E Step KPf Chase Pf r D   62590739c502: P2 M Lateral Theory E Step KPf Chase Pf r D   62590739c502
-- statement:
--   The P2 M Lateral Theory E Step KPf Chase Pf r D   62590739c502 construction uses the P2 M Lateral Theory E Step KPf Chase Pf r D   62590739c502 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction/StepKOf.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerInduction/StepKOf.lean#L21-L23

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

theorem P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502 (D : J ⥤ Scheme.{0}) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U : X.Opens) {k l : J}
    (f : k ⟶ j0) (g : l ⟶ k) : rD D e U f g ≫ (lv D e U f).ι = (lv D e U (g ≫ f)).ι ≫ D.map g := by sorry

alias «LateralTheory».«E».«StepKPf».«ChasePf».«rD_ι» := P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
