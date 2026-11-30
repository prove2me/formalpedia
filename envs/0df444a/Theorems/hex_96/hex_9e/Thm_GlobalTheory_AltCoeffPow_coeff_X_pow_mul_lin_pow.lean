-- Prove2me | Theorems.hex_96.hex_9e.Thm_GlobalTheory_AltCoeffPow_coeff_X_pow_mul_lin_pow
-- name    : GlobalTheory.AltCoeffPow.coeff_X_pow_mul_lin_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:24:52.574582+00:00
-- url     : https://prove2.me/theorems/969ef3ca-d2bc-4f78-b51c-5bb0f04cd48a
-- title:
--   Alt Coeff Pow: coeff X pow mul lin pow
-- statement:
--   The Alt Coeff Pow construction uses the coeff X pow mul lin pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L23-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L23-L54

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.AltCoeffPow

theorem GlobalTheory.AltCoeffPow.coeff_X_pow_mul_lin_pow {α : Type} [Fintype α] [DecidableEq α] (e : α →₀ ℕ) (a : α → ℝ)
    (x₀ : α) (m M : ℕ) (h : M + m = ∑ x, e x) :
    coeff e (X x₀ ^ m * (∑ x, a x • X x : MvPolynomial α ℝ) ^ M) =
      (M.factorial : ℝ) * ∏ x, dv (Finsupp.single x₀ m x) (e x) (a x) := by sorry
