-- Prove2me | Theorems.hex_90.hex_b9.Thm_V7_Stage1E03_allInterpolationChecks_eq_source
-- name    : V7.Stage1E03.allInterpolationChecks_eq_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:20:50.52382+00:00
-- url     : https://prove2.me/theorems/90b9d9fa-905b-5df9-962c-edab36ebb0d8
-- title:
--   Stage1 E03: all Interpolation Checks eq source
-- statement:
--   The Stage1 E03 construction uses the all Interpolation Checks eq source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean#L66-L79
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean#L66-L79

import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.refinementPropDecidable

theorem V7.Stage1E03.allInterpolationChecks_eq_source (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n : ℕ) (U : Point d) (obsAt : ℕ → Observation d)
    (hobs : ∀ i, i ≤ n → obsAt i = inst.oracle.observe
      (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) i).current) :
    allInterpolationChecks n obsAt =
      allInterpolationChecks n (fun i => inst.oracle.observe
        (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) i).current) := by sorry
