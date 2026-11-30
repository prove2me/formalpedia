-- Prove2me | Theorems.hex_5a.hex_3f.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_measurable
-- name    : V7.Stage7StrictRandomizedExpected.causalTrace_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:25:14.764151+00:00
-- url     : https://prove2.me/theorems/5a3f99c0-edc5-477c-b619-900b75812e64
-- title:
--   Stage7 Strict Randomized Expected: causal Trace measurable
-- statement:
--   Measurability of the complete finite causal recursion, proved directly
--   from the frozen cylinder generators and the joint method fields.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/MeasurableTrace.lean#L192-L208
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/MeasurableTrace.lean#L192-L208

import Definitions.hex_3c.hex_be.Def_V7_Proofs_Stage6StrictDeterministic_Closure
import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected

theorem V7.Stage7StrictRandomizedExpected.causalTrace_measurable {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (hobserve : Measurable oracle.observe) :
    ∀ n : ℕ, Measurable (causalTrace method x0 oracle n) := by sorry
