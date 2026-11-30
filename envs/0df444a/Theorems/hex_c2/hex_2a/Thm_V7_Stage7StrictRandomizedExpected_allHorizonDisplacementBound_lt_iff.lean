-- Prove2me | Theorems.hex_c2.hex_2a.Thm_V7_Stage7StrictRandomizedExpected_allHorizonDisplacementBound_lt_iff
-- name    : V7.Stage7StrictRandomizedExpected.allHorizonDisplacementBound_lt_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:47:02.687873+00:00
-- url     : https://prove2.me/theorems/c22a7462-a487-49cd-a818-77088559ba7a
-- title:
--   Stage7 Strict Randomized Expected: all Horizon Displacement Bound lt iff
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the all Horizon Displacement Bound lt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L47-L90
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L47-L90

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable

theorem V7.Stage7StrictRandomizedExpected.allHorizonDisplacementBound_lt_iff
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint) (eps : ℝ)
    (N : ℕ) (ω : Ω) {H : ℝ} (hH : 0 < H) :
    allHorizonDisplacementBound method x0 eps N ω < H ↔
      (∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
        obs.point 0 - x0 0 < H) ∧
      ∀ m ≤ N,
        (method ω).output m
          (causalTrace method x0 (strictAffineOracle eps x0) m ω) 0 - x0 0 < H := by sorry
