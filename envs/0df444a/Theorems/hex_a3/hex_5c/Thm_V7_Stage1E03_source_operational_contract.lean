-- Prove2me | Theorems.hex_a3.hex_5c.Thm_V7_Stage1E03_source_operational_contract
-- name    : V7.Stage1E03.source_operational_contract
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:24.656396+00:00
-- url     : https://prove2.me/theorems/a35c8146-95b5-5293-bc20-dc4a5bffc026
-- title:
--   Stage1 E03: source operational contract
-- statement:
--   The Stage1 E03 construction uses the source operational contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L405-L526
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L405-L526

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.source_operational_contract (inst : PositiveInstance 2 d x0)
    (eps M D : ℝ) (n : ℕ) (hM : 0 < M) (hn : 1 ≤ n)
    (report : TrialReport d) (hshape : FullReportShape inst eps M n report) :
    EuclideanTrialOperationalContract x0 M D inst report
      (sourcePhaseAData inst M D n)
      (sourcePhaseBData inst M n (sourceU inst M n)) := by sorry
