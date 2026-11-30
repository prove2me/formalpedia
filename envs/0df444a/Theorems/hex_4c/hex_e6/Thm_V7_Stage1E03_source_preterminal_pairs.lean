-- Prove2me | Theorems.hex_4c.hex_e6.Thm_V7_Stage1E03_source_preterminal_pairs
-- name    : V7.Stage1E03.source_preterminal_pairs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:41:36.051983+00:00
-- url     : https://prove2.me/theorems/4ce689e7-da5d-4387-8a0f-eed20deb0aac
-- title:
--   Stage1 E03: source preterminal pairs
-- statement:
--   The Stage1 E03 construction uses the source preterminal pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L73-L96
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L73-L96

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.source_preterminal_pairs (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∀ check ∈ phaseAGuardsFrom inst M 0 n ++
        sourceInterpolationSchedule inst M n,
      check.xPair ∈ phaseATraceFrom inst M 0 n ++ sourceNewTrace inst M n ∧
      check.yPair ∈ phaseATraceFrom inst M 0 n ++ sourceNewTrace inst M n := by sorry
