-- Prove2me | Theorems.hex_a0.hex_7d.Thm_V7_Stage1E03_eval_phaseA_eq_source
-- name    : V7.Stage1E03.eval_phaseA_eq_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:29.391013+00:00
-- url     : https://prove2.me/theorems/a07d5353-964f-5ae2-9e3e-68a3331e9dcc
-- title:
--   Stage1 E03: eval phase A eq source
-- statement:
--   The Stage1 E03 construction uses the eval phase A eq source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean#L195-L266
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean#L195-L266

import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.refinementPropDecidable

theorem V7.Stage1E03.eval_phaseA_eq_source (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) : ∀ fuel k
    (last : Option (Observation d)) (history : List (Observation d))
    (guards : List (ObservableGuardCheck d)),
    k + fuel = n →
    (fuel = 0 → last = some (inst.oracle.observe
      (sourceEstimateState inst.oracle M x0 n).accelerated)) →
    Program.eval inst.oracle (phaseABudget n fuel)
      (phaseAProgram eps M x0 n k
        (sourceEstimateState inst.oracle M x0 k) last guards fuel) history =
      prependReport history guards (sourcePhaseAReport inst eps M n k fuel) := by sorry
