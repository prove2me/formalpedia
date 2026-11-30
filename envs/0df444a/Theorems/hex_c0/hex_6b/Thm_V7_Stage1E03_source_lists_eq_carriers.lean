-- Prove2me | Theorems.hex_c0.hex_6b.Thm_V7_Stage1E03_source_lists_eq_carriers
-- name    : V7.Stage1E03.source_lists_eq_carriers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:07.301818+00:00
-- url     : https://prove2.me/theorems/c06b3a75-b49b-4b4d-906c-39a36de11b37
-- title:
--   Stage1 E03: source lists eq carriers
-- statement:
--   The Stage1 E03 construction uses the source lists eq carriers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L262-L278
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L262-L278

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.source_lists_eq_carriers (inst : PositiveInstance 2 d x0)
    (M D : ℝ) (n : ℕ) :
    let phaseA := sourcePhaseAData inst M D n
    let phaseB := sourcePhaseBData inst M n (sourceU inst M n)
    sourcePlannedTrace inst M n = euclideanPlannedTrace inst phaseA phaseB ∧
    sourceGuardSchedule inst M n = euclideanGuardSchedule inst phaseA phaseB := by sorry
