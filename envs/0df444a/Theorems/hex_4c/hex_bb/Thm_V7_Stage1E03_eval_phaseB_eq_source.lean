-- Prove2me | Theorems.hex_4c.hex_bb.Thm_V7_Stage1E03_eval_phaseB_eq_source
-- name    : V7.Stage1E03.eval_phaseB_eq_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:06.636312+00:00
-- url     : https://prove2.me/theorems/4cbb686d-d142-4cb2-aa92-0bbedda7c5c7
-- title:
--   Stage1 E03: eval phase B eq source
-- statement:
--   The Stage1 E03 construction uses the eval phase B eq source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean#L114-L193
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean#L114-L193

import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.refinementPropDecidable

theorem V7.Stage1E03.eval_phaseB_eq_source (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (U : Point d) : ∀ fuel i
    (exec : O3.OGMGExecutionState d) (obsAt : ℕ → Observation d)
    (history : List (Observation d))
    (guards : List (ObservableGuardCheck d)),
    i + fuel = n →
    exec = O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) i →
    (∀ j, j ≤ i → obsAt j = inst.oracle.observe
      (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) j).current) →
    Program.eval inst.oracle (fuel + 1)
      (phaseBProgram eps M n i exec obsAt guards fuel) history =
      prependReport history guards
        (let cfg := O3.stage9ExecutionConfig n inst.oracle M U
         let pre := (List.range fuel).map fun j =>
           inst.oracle.observe (O3.ogmgState cfg (i + j + 1)).current
         prependReport pre [] (sourcePhaseBSuffix inst eps M n U)) := by sorry
