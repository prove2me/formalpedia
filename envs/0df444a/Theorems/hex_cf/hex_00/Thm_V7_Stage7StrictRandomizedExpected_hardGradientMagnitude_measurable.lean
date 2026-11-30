-- Prove2me | Theorems.hex_cf.hex_00.Thm_V7_Stage7StrictRandomizedExpected_hardGradientMagnitude_measurable
-- name    : V7.Stage7StrictRandomizedExpected.hardGradientMagnitude_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:35:35.593941+00:00
-- url     : https://prove2.me/theorems/cf00b9b0-571e-4dd6-848f-2095cfae8864
-- title:
--   Stage7 Strict Randomized Expected: hard Gradient Magnitude measurable
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the hard Gradient Magnitude measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Randomized.lean#L35-L49
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Randomized.lean#L35-L49

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic

theorem V7.Stage7StrictRandomizedExpected.hardGradientMagnitude_measurable (eps : ℝ) (x0 : StrictPoint) (H : ℝ) :
    Measurable (fun x : StrictPoint =>
      |(hardOracle eps x0 H).gradient x 0|) := by sorry
