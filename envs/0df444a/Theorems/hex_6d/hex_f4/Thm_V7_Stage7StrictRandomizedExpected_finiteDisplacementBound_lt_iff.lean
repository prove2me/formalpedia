-- Prove2me | Theorems.hex_6d.hex_f4.Thm_V7_Stage7StrictRandomizedExpected_finiteDisplacementBound_lt_iff
-- name    : V7.Stage7StrictRandomizedExpected.finiteDisplacementBound_lt_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:47:01.050054+00:00
-- url     : https://prove2.me/theorems/6df49326-1a45-4317-8d5a-c074912e7d80
-- title:
--   Stage7 Strict Randomized Expected: finite Displacement Bound lt iff
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the finite Displacement Bound lt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Displacement.lean#L72-L81
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Displacement.lean#L72-L81

import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
set_option autoImplicit true
open MeasureTheory Filter
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic

theorem V7.Stage7StrictRandomizedExpected.finiteDisplacementBound_lt_iff
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (N : ℕ) (ω : Ω) {H : ℝ} (hH : 0 < H) :
    finiteDisplacementBound method x0 oracle N ω < H ↔
      (∀ obs ∈ causalTrace method x0 oracle N ω,
        obs.point 0 - x0 0 < H) ∧
      (method ω).output N (causalTrace method x0 oracle N ω) 0 - x0 0 < H := by sorry
