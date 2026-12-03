-- Prove2me | Theorems.hex_55.hex_b4.Thm_LateralTheory_E_ChaseBPf_kv_pm
-- name    : LateralTheory.E.ChaseBPf.kv_pm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T20:39:01.469356+00:00
-- url     : https://prove2.me/theorems/55b4df65-3496-5d3e-9b08-f8ac17ae0128
-- title:
--   Chase BPf: kv pm
-- statement:
--   The Chase BPf construction uses the kv pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean#L78-L86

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

theorem LateralTheory.E.ChaseBPf.kv_pm (D : J ⥤ Scheme.{0}) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U V : X.Opens) {k l : J}
    (f : k ⟶ j0) (g : l ⟶ k) : (kv D e U V (g ≫ f)).hom ≫ pm D e U V f g = rD D e (U ⊓ V) f g ≫ (kv D e U V f).hom := by sorry
