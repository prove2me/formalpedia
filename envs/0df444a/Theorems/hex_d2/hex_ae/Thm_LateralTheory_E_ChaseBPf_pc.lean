-- Prove2me | Theorems.hex_d2.hex_ae.Thm_LateralTheory_E_ChaseBPf_pc
-- name    : LateralTheory.E.ChaseBPf.pc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T20:38:54.083043+00:00
-- url     : https://prove2.me/theorems/d2ae3239-5a6f-55ab-890a-50de6632be3a
-- title:
--   Chase BPf: pc
-- statement:
--   The Chase BPf construction uses the pc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChaseBPf.lean#L11-L14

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

theorem LateralTheory.E.ChaseBPf.pc {R : Type} [CommRing R] {A B C : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C) (F : Shv R) (n : ℤ)
    (x : H R (sch.obj C) F n) :
    pull R (sch.map (a ≫ b)) F n x = pull R (sch.map a) F n (pull R (sch.map b) F n x) := by sorry
