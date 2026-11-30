-- Prove2me | Theorems.hex_90.hex_32.Thm_V7_Stage1E03_source_phaseA_guard_mem
-- name    : V7.Stage1E03.source_phaseA_guard_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:25:02.143558+00:00
-- url     : https://prove2.me/theorems/90325533-74af-4716-9582-3dc05c18c242
-- title:
--   Stage1 E03: source phase A guard mem
-- statement:
--   The Stage1 E03 construction uses the source phase A guard mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L352-L363
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L352-L363

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.source_phaseA_guard_mem (inst : PositiveInstance 2 d x0)
    (M D : ℝ) (n k : ℕ) (hk : k < n) :
    exactGuardCheck .upperModel inst.oracle
      ((sourcePhaseAData inst M D n).y k)
      ((sourcePhaseAData inst M D n).x (k + 1)) ∈
      sourceGuardSchedule inst M n := by sorry
