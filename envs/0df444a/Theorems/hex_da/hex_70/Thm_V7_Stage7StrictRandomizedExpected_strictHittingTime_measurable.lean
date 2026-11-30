-- Prove2me | Theorems.hex_da.hex_70.Thm_V7_Stage7StrictRandomizedExpected_strictHittingTime_measurable
-- name    : V7.Stage7StrictRandomizedExpected.strictHittingTime_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:37:19.526448+00:00
-- url     : https://prove2.me/theorems/da703b54-20b4-406b-b699-7e6e9764783c
-- title:
--   Stage7 Strict Randomized Expected: strict Hitting Time measurable
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the strict Hitting Time measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L154-L175
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L154-L175

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable

theorem V7.Stage7StrictRandomizedExpected.strictHittingTime_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (eps H : ℝ) (heps : ∀ ω, (method ω).eps = eps) :
    Measurable (fun ω => strictHittingTime (method ω) (hardOracle eps x0 H)
      (fun N => causalTrace method x0 (hardOracle eps x0 H) N ω)) := by sorry
