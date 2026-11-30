-- Prove2me | Theorems.hex_bc.hex_b4.Thm_GlobalTheory_monomial_pderiv_difference_primitive
-- name    : GlobalTheory.monomial_pderiv_difference_primitive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:05.290422+00:00
-- url     : https://prove2.me/theorems/bcb42e82-32a8-4536-b8cc-dbe70eca6e4f
-- title:
--   Global Theory: monomial pderiv difference primitive
-- statement:
--   The Global Theory construction uses the monomial pderiv difference primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonomialPderivDifferencePrimitiveExists.lean#L6-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonomialPderivDifferencePrimitiveExists.lean#L6-L69

import Mathlib
import Definitions.hex_13.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialPderivDifferencePrimitiveExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory

theorem GlobalTheory.monomial_pderiv_difference_primitive (n : ℕ) (i i' : Fin (n + 1)) (hii : i ≠ i') :
    ∀ b : ℕ, ∀ (α : Fin (n + 1) →₀ ℕ) (c : ℝ), α i' = b →
    ∃ J₁ R : MvPolynomial (Fin (n + 1)) ℝ, pderiv i' J₁ - pderiv i J₁ = monomial α c ∧
      J₁ = (-(1 / ((α i : ℝ) + 1))) • (X i * monomial α c) + R ∧
      ∀ β ∈ R.support, β i' < α i' ∧ ∀ j, j ≠ i → j ≠ i' → β j = α j := by sorry
