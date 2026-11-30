-- Prove2me | Theorems.hex_90.hex_f5.Thm_V7_Stage5AboveTwoLowerS5F_physicalObservation_observe
-- name    : V7.Stage5AboveTwoLowerS5F.physicalObservation_observe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:43:08.302027+00:00
-- url     : https://prove2.me/theorems/90f5bc0c-187b-4267-8291-d8e5e60c89fb
-- title:
--   Stage5 Above Two Lower S5 F: physical Observation observe
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the physical Observation observe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalScaling.lean#L40-L46
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalScaling.lean#L40-L46

import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F

theorem V7.Stage5AboveTwoLowerS5F.physicalObservation_observe (x0 : Point d) {L R rT : ℝ}
    (hR : 0 < R) (hrT : 0 < rT) (bar : PairOracle d) (z : Point d) :
    physicalObservation x0 L R rT (bar.observe z) =
      (physicalOracle x0 L R rT bar).observe (physicalForward x0 R rT z) := by sorry
