-- Prove2me | Theorems.hex_64.hex_d0.Thm_V7_Stage7StrictRandomizedExpected_querySuccessEvent_measurable
-- name    : V7.Stage7StrictRandomizedExpected.querySuccessEvent_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:35:23.306291+00:00
-- url     : https://prove2.me/theorems/64d09f4d-b359-52d8-b960-108131003513
-- title:
--   Stage7 Strict Randomized Expected: query Success Event measurable
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the query Success Event measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Randomized.lean#L67-L97
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Randomized.lean#L67-L97

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic

theorem V7.Stage7StrictRandomizedExpected.querySuccessEvent_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (hobserve : Measurable oracle.observe)
    (hgrad : Measurable (fun x : StrictPoint => |oracle.gradient x 0|))
    (eps : ℝ) (heps : ∀ ω, (method ω).eps = eps) :
    ∀ n : ℕ, MeasurableSet {ω |
      ∃ obs ∈ causalTrace method x0 oracle n ω,
        |oracle.gradient obs.point 0| ≤ (method ω).eps} := by sorry
