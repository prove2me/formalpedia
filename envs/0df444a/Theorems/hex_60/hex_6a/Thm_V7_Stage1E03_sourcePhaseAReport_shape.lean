-- Prove2me | Theorems.hex_60.hex_6a.Thm_V7_Stage1E03_sourcePhaseAReport_shape
-- name    : V7.Stage1E03.sourcePhaseAReport_shape
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:36.245155+00:00
-- url     : https://prove2.me/theorems/606afdb3-d084-48a2-a353-66245e11fa60
-- title:
--   Stage1 E03: source Phase AReport shape
-- statement:
--   The Stage1 E03 construction uses the source Phase AReport shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Shapes.lean#L120-L219
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Shapes.lean#L120-L219

import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.shapesPropDecidable

theorem V7.Stage1E03.sourcePhaseAReport_shape (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) : ∀ fuel k, k + fuel = n →
    let report := sourcePhaseAReport inst eps M n k fuel
    (∃ r < fuel, ∃ failed,
      FailureLedger 2 M report failed ∧
      GuardPairsInTrace report ∧
      report.trace <+: phaseATraceFrom inst M k fuel ∧
      report.checkedGuards <+: phaseAGuardsFrom inst M k fuel ∧
      report.trace.length = 2 * (r + 1) ∧
      report.checkedGuards.length = r + 1 ∧
      failed.kind = .upperModel) ∨
    ((∀ check ∈ phaseAGuardsFrom inst M k fuel, CheckHolds 2 M check) ∧
      report = prependReport (phaseATraceFrom inst M k fuel)
        (phaseAGuardsFrom inst M k fuel)
        (sourcePhaseBReport inst eps M n
          (sourceEstimateState inst.oracle M x0 n).accelerated)) := by sorry
