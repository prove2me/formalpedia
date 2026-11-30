-- Prove2me | Theorems.hex_81.hex_3e.Thm_V7_Stage7StrictRandomizedExpected_allHorizonDisplacementBound_measurable
-- name    : V7.Stage7StrictRandomizedExpected.allHorizonDisplacementBound_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:47:01.546308+00:00
-- url     : https://prove2.me/theorems/813e1916-4085-4091-8dca-616c150f4019
-- title:
--   Stage7 Strict Randomized Expected: all Horizon Displacement Bound measurable
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the all Horizon Displacement Bound measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L26-L45
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L26-L45

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable

theorem V7.Stage7StrictRandomizedExpected.allHorizonDisplacementBound_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint) (eps : ℝ) :
    ∀ N, Measurable (allHorizonDisplacementBound method x0 eps N) := by sorry
