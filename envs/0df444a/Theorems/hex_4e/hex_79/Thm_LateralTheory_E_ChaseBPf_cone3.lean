-- Prove2me | Theorems.hex_4e.hex_79.Thm_LateralTheory_E_ChaseBPf_cone3
-- name    : LateralTheory.E.ChaseBPf.cone3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T20:39:01.476159+00:00
-- url     : https://prove2.me/theorems/4e7943b3-cce4-5b47-8c13-be5439271ea7
-- title:
--   Chase BPf: cone3
-- statement:
--   The Chase BPf construction uses the cone3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean#L101-L105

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

theorem LateralTheory.E.ChaseBPf.cone3 [IsCofiltered J] {j0 k k1 k2 : J} (f : k ⟶ j0) (f1 : k1 ⟶ j0) (f2 : k2 ⟶ j0) :
    ∃ (l : J) (g : l ⟶ k) (g1 : l ⟶ k1) (g2 : l ⟶ k2), g1 ≫ f1 = g ≫ f ∧ g2 ≫ f2 = g ≫ f := by sorry
