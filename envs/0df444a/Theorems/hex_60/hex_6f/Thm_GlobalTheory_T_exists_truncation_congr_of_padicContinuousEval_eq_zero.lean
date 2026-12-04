-- Prove2me | Theorems.hex_60.hex_6f.Thm_GlobalTheory_T_exists_truncation_congr_of_padicContinuousEval_eq_zero
-- name    : GlobalTheory.T.exists_truncation_congr_of_padicContinuousEval_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:48.174232+00:00
-- url     : https://prove2.me/theorems/606fd2c9-a870-5fe9-87ed-9b48d978f655
-- title:
--   T: exists truncation congr of padic Continuous Eval eq zero
-- statement:
--   The T construction uses the exists truncation congr of padic Continuous Eval eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTruncationCongrOfPadicContinuousEvalEqZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTruncationCongrOfPadicContinuousEvalEqZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTruncationCongrOfPadicContinuousEvalEqZero
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_de.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTruncationCongrOfPadicContinuousEvalEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.QLog
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_truncation_congr_of_padicContinuousEval_eq_zero : ∀ (p : ℕ) (O A : Type) [CommRing O] [CommRing A] [Algebra O A] (d : ℕ) (x : Fin d → A) (E : MvPowerSeries (Fin d) O →ₐ[O] A), IsEval p x E → ∀ (n N : ℕ) (f : MvPowerSeries (Fin d) O), E f = 0 → ∃ P : MvPolynomial (Fin d) O, (∀ α : Fin d →₀ ℕ, N ≤ α.degree → MvPolynomial.coeff α P = 0) ∧ (∀ α : Fin d →₀ ℕ, α.degree < N → MvPolynomial.coeff α P = MvPowerSeries.coeff α f) ∧ MvPolynomial.aeval x P ∈ Ideal.span (Set.range x) ^ N ⊔ Ideal.span {(p : A) ^ n} := by sorry
