-- Prove2me | Theorems.hex_6d.hex_40.Thm_GlobalTheory_addVal_eq_zero_of_root_sub_const
-- name    : GlobalTheory.addVal_eq_zero_of_root_sub_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:19.994587+00:00
-- url     : https://prove2.me/theorems/6d4040d1-a04f-4f92-bdea-638392e3821c
-- title:
--   Global Theory: add Val eq zero of root sub const
-- statement:
--   The Global Theory construction uses the add Val eq zero of root sub const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesAlgebraicConstant.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesAlgebraicConstant.lean#L8-L16

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesAlgebraicConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
open GlobalTheory

theorem GlobalTheory.addVal_eq_zero_of_root_sub_const {k K : Type} [Field k] [Field K] (φ : k →+* K)
    (v : AddValuation K (WithTop ℤ)) (hv : ∀ a : k, a ≠ 0 → v (φ a) = 0) (f : K) (P : k[X])
    (hP : P ≠ 0) (hf : eval₂ φ f P = 0) (c : k) (h : f - φ c ≠ 0) : v (f - φ c) = 0 := by sorry
