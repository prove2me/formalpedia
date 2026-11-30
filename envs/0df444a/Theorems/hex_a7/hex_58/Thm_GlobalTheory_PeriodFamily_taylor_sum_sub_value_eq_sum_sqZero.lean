-- Prove2me | Theorems.hex_a7.hex_58.Thm_GlobalTheory_PeriodFamily_taylor_sum_sub_value_eq_sum_sqZero
-- name    : GlobalTheory.PeriodFamily.taylor_sum_sub_value_eq_sum_sqZero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:55:59.639877+00:00
-- url     : https://prove2.me/theorems/a7581af8-6709-5b7b-b9b0-379b8f812372
-- title:
--   Period Family: taylor sum sub value eq sum sq Zero
-- statement:
--   The Period Family construction uses the taylor sum sub value eq sum sq Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorSumSubValueEqSumSqZero.lean#L9-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorSumSubValueEqSumSqZero.lean#L9-L52

import Mathlib
import Definitions.hex_33.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraFormalProperties
import Definitions.hex_0f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorAddSquareZeroNilpotent
import Definitions.hex_f4.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorSumSubValueEqSumSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodFamily

theorem GlobalTheory.PeriodFamily.taylor_sum_sub_value_eq_sum_sqZero : ∀ {I : Type} [Fintype I] [DecidableEq I] {D : Type} [CommRing D] [Algebra ℂ D] (J : Ideal D) (N : ℕ), (∀ s : Fin (N + 1) → D, (∀ a, s a ∈ J) → ∏ a, s a = 0) → ∀ (r : ℕ) (n : Fin r → I → D), (∀ j i, n j i ∈ J) → (∀ j i i', n j i * n j i' = 0) → ∀ {K : Type} (f : K → (I → ℂ) → ℂ), (∀ a, AnalyticAt ℂ (f a) 0) → ∃ n' : Fin r → K → D, (∀ j a, n' j a ∈ J) ∧ (∀ j a b, n' j a * n' j b = 0) ∧ ∀ a, GlobalTheory.PeriodFamily.taylor N (fun i ↦ ∑ j, n j i) (f a) - algebraMap ℂ D (f a 0) = ∑ j, n' j a := by sorry
