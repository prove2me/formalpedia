-- Prove2me | Theorems.hex_8d.hex_4a.Thm_V7_Stage7StrictRandomizedExpected_success_impossible_on_bounded_affine_event
-- name    : V7.Stage7StrictRandomizedExpected.success_impossible_on_bounded_affine_event
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:46:31.719805+00:00
-- url     : https://prove2.me/theorems/8d4adafa-b7e1-4044-9ae6-0fbee4f32f6a
-- title:
--   Stage7 Strict Randomized Expected: success impossible on bounded affine event
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the success impossible on bounded affine event property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Randomized.lean#L131-L166
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Randomized.lean#L131-L166

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic

theorem V7.Stage7StrictRandomizedExpected.success_impossible_on_bounded_affine_event
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (eps H : ℝ) (heps0 : 0 < eps)
    (heps : ∀ ω, (method ω).eps = eps)
    (hx0 : ∀ ω, (method ω).x0 = x0) (N : ℕ) (ω : Ω)
    (hgood :
      (∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
        obs.point 0 - x0 0 < H) ∧
      (method ω).output N
        (causalTrace method x0 (strictAffineOracle eps x0) N ω) 0 - x0 0 < H) :
    ¬ StrictSuccessThrough (method ω) (hardOracle eps x0 H)
      (causalTrace method x0 (hardOracle eps x0 H) N ω) N := by sorry
