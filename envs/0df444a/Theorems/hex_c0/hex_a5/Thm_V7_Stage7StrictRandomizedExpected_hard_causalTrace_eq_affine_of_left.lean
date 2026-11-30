-- Prove2me | Theorems.hex_c0.hex_a5.Thm_V7_Stage7StrictRandomizedExpected_hard_causalTrace_eq_affine_of_left
-- name    : V7.Stage7StrictRandomizedExpected.hard_causalTrace_eq_affine_of_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:46:22.705679+00:00
-- url     : https://prove2.me/theorems/c0a510d3-173a-4581-8992-3d8ca9b2c5a5
-- title:
--   Stage7 Strict Randomized Expected: hard causal Trace eq affine of left
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the hard causal Trace eq affine of left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Randomized.lean#L9-L33
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Randomized.lean#L9-L33

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic

theorem V7.Stage7StrictRandomizedExpected.hard_causalTrace_eq_affine_of_left
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (eps H : ℝ)
    (x0 : StrictPoint) (ω : Ω) (N : ℕ)
    (hleft : ∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
      obs.point 0 - x0 0 < H) :
    causalTrace method x0 (hardOracle eps x0 H) N ω =
      causalTrace method x0 (strictAffineOracle eps x0) N ω := by sorry
