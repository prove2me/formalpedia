-- Prove2me | Theorems.hex_bf.hex_f8.Thm_V7_Stage7StrictRandomizedExpected_finiteDisplacementBound_measurable
-- name    : V7.Stage7StrictRandomizedExpected.finiteDisplacementBound_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:45:47.400382+00:00
-- url     : https://prove2.me/theorems/bff8b43f-f42c-5d1b-b745-090a06048c2f
-- title:
--   Stage7 Strict Randomized Expected: finite Displacement Bound measurable
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the finite Displacement Bound measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Displacement.lean#L62-L70
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Displacement.lean#L62-L70

import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
set_option autoImplicit true
open MeasureTheory Filter
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic

theorem V7.Stage7StrictRandomizedExpected.finiteDisplacementBound_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (hobserve : Measurable oracle.observe) (N : ℕ) :
    Measurable (finiteDisplacementBound method x0 oracle N) := by sorry
