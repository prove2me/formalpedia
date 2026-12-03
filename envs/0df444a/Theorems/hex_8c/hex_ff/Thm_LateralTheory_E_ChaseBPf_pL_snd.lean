-- Prove2me | Theorems.hex_8c.hex_ff.Thm_LateralTheory_E_ChaseBPf_pL_snd
-- name    : LateralTheory.E.ChaseBPf.pL_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T20:38:54.035895+00:00
-- url     : https://prove2.me/theorems/8cffaabe-230f-5a03-873a-92185ade9b59
-- title:
--   Chase BPf: p L snd
-- statement:
--   The Chase BPf construction uses the p L snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean#L91-L92

import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Definitions.hex_00.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_ChaseBPf
import Theorems.hex_52.hex_cd.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
import Theorems.hex_6f.hex_cb.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38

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
  LateralTheory.E.StepKPf.ChasePf
open LateralTheory LateralTheory.E LateralTheory.E.ChaseBPf
variable {J : Type} [SmallCategory J]

theorem LateralTheory.E.ChaseBPf.pL_snd {D : J ⥤ Scheme.{0}} (c : Cone D) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U V : X.Opens) {k : J}
    (f : k ⟶ j0) : pL c e U V f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ rL c e V f := by sorry
