-- Prove2me | Theorems.hex_80.hex_e6.Thm_V7_Stage7StrictRandomizedExpected_boundedDisplacementEvent_measurable
-- name    : V7.Stage7StrictRandomizedExpected.boundedDisplacementEvent_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:35:51.780087+00:00
-- url     : https://prove2.me/theorems/80e616f0-1f16-4430-896f-8dfdba4bcaaf
-- title:
--   Stage7 Strict Randomized Expected: bounded Displacement Event measurable
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the bounded Displacement Event measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Displacement.lean#L83-L97
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Displacement.lean#L83-L97

import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
set_option autoImplicit true
open MeasureTheory Filter
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic

theorem V7.Stage7StrictRandomizedExpected.boundedDisplacementEvent_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (hobserve : Measurable oracle.observe)
    (N : ℕ) {H : ℝ} (hH : 0 < H) :
    MeasurableSet {ω |
      (∀ obs ∈ causalTrace method x0 oracle N ω,
        obs.point 0 - x0 0 < H) ∧
      (method ω).output N (causalTrace method x0 oracle N ω) 0 - x0 0 < H} := by sorry
